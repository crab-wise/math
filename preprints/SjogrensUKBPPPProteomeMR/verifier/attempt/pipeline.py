#!/usr/bin/env python3
"""Rebuild the Sun cis plasma screen from primary sources or a read-only cache.
Requirements: Python >=3.10, requests, openpyxl, scipy, numpy, tabix on PATH.
"""
import argparse
import collections
import csv
import gzip
import hashlib
import json
import math
import re
import struct
import subprocess
import tempfile
import time
import xml.etree.ElementTree as ET
import zlib
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from urllib.parse import urlencode

import requests

ROOT = Path(__file__).resolve().parents[1]
SPEC = json.loads((ROOT / 'ProblemSpec.json').read_text())
SUN, SAL, BLOOD = SPEC['eqtl_sources']
FG, MVP = SPEC['gwas_sources'][0], SPEC['replication_gwas_sources'][0]
GWAS = [
    (FG, 'finngen_R12_M13_SJOGREN.gz', 810278255, '51fdb247ebf4864d6338802a4e92cada'),
    (MVP, 'GCST90478853.h.tsv.gz', 1099510985, 'acc7a4a0326ac5054d3e4a8c46957a45'),
]
OT = 'https://api.platform.opentargets.org/api/v4/graphql'
DISEASE = SPEC['opentargets_disease_id']
CLINICAL = SPEC['pursued_clinical_targets']


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def fetch(url, interval=None, query=None):
    for trial in range(9):
        try:
            headers = {}
            if interval:
                start, stop = interval
                headers['Range'] = f'bytes={start}-{stop}'
            opts = {'json': {'query': query}} if query else {}
            with requests.request('POST' if query else 'GET', url, timeout=(10, 80),
                                  headers=headers, stream=True, **opts) as r:
                r.raise_for_status()
                if interval:
                    span = r.headers.get('Content-Range', '')
                    require(r.status_code == 206 and span.startswith(f'bytes {start}-{stop}/'), span)
                raw = r.content
                if interval:
                    require(len(raw) == stop-start+1, 'Range truncated')
                if query:
                    response = r.json()
                    require('data' in response and not response.get('errors'), str(response)[:300])
                return raw
        except (requests.RequestException, ValueError) as e:
            if trial == 8:
                raise
            print('Retry', url[:100], interval, str(e)[:140], flush=True)
            time.sleep(min(10, 1+trial))


def assemble(url, path, length):
    # Disk-backed, resumable byte ranges. No GWAS is read into memory in full.
    chunk = 8 << 20
    parts = path.with_suffix('.parts')
    parts.mkdir(exist_ok=True)

    def download(a):
        b = min(a+chunk, length)-1
        p = parts / str(a)
        if not p.exists() or p.stat().st_size != b-a+1:
            p.write_bytes(fetch(url, (a, b)))
        return p

    with ThreadPoolExecutor(3) as pool, path.open('wb') as dest:
        for i, part in enumerate(pool.map(download, range(0, length, chunk))):
            dest.write(part.read_bytes())
            if i % 20 == 0:
                print(path.name, dest.tell(), '/', length, flush=True)
    for p in parts.glob('[0-9]*'):
        p.unlink()
    parts.rmdir()


class Cache:
    def __init__(self, offline=None):
        self.offline = offline is not None
        self.base = Path(offline or ROOT / 'data_cache').absolute()
        if not self.offline:
            self.base.mkdir(exist_ok=True)
        self.files = {}

    def get(self, name, url, *, interval=None, query=None, full=None):
        if not full and not interval:
            url = url.replace('http://', 'https://')
        path = self.base / name
        if not path.is_file():
            if self.offline:
                raise FileNotFoundError(f'Missing offline input {name}')
            tmp = path.with_suffix(path.suffix+'.tmp')
            if full:
                assemble(url, tmp, full[0])
            else:
                tmp.write_bytes(fetch(url, interval, query))
            tmp.replace(path)
        sha = hashlib.sha256()
        md5 = hashlib.md5()
        with path.open('rb') as f:
            for block in iter(lambda: f.read(2**20), b''):
                sha.update(block)
                if full:
                    md5.update(block)
        length = path.stat().st_size
        if full:
            require((length, md5.hexdigest()) == full, f'Source integrity failure: {name}')
        rel = str(path.relative_to(ROOT)) if path.is_relative_to(ROOT) else str(path)
        entry = dict(source_url=url, local_path=rel, sha256=sha.hexdigest(), bytes=length)
        if interval:
            require(length == interval[1]-interval[0]+1, f'Incomplete {name}')
            entry['range'] = f'bytes={interval[0]}-{interval[1]}'
        if query:
            entry.update(method='POST', graphql=query)
        self.files[name] = entry
        return path

    def gwas(self):
        paths = []
        headers = [
            '#chrom pos ref alt rsids nearest_genes pval mlogp beta sebeta af_alt',
            'chromosome base_pair_location effect_allele other_allele odds_ratio standard_error '
            'effect_allele_frequency p_value rsid ci_upper ci_lower alt n case_af num_cases control_af num_controls'
        ]
        for (src, name, length, md5), header in zip(GWAS, headers):
            self.get(name+'.tbi', src['tbi_url'])
            path = self.get(name, src['url'], full=(length, md5))
            with gzip.open(path, 'rt') as stream:
                cols = header.split()
                require(stream.readline().split()[:len(cols)]==cols, f'Unexpected columns in {name}')
            paths.append(path)
        return paths


def sources(cache):
    xlsx = cache.get('Sun2023.xlsx', SUN['url'])
    require(cache.files[xlsx.name]['sha256'] ==
            'e174964b81e0d16f84e485593d4b349e9c24790f60983724d4f9f37681938cc7', 'Unexpected supplement')
    meta = json.loads(cache.get('finngen.json', FG['metadata_url']).read_text())
    require(meta['phenocode'] == 'M13_SJOGREN', 'Wrong FinnGen endpoint')
    mvp_meta = cache.get('GCST90478853.h.tsv.gz-meta.yaml', MVP['url']+'-meta.yaml').read_text()
    require(all(x in mvp_meta for x in (GWAS[1][3],'GRCh38',DISEASE,'GCST90478853','European',
        'is_harmonised: true','Sicca syndrome (PheCode 709.2)')), 'MVP release mismatch')
    cat = cache.get('tabix_ftp_paths.tsv', 'https://raw.githubusercontent.com/eQTL-Catalogue/'
                    'eQTL-Catalogue-resources/master/tabix/tabix_ftp_paths.tsv')
    with cat.open() as f:
        tissues = {r['dataset_id']: r for r in csv.DictReader(f, delimiter='\t')
                   if r['dataset_id'] in ('QTD000276', 'QTD000356')}
    for q, group in [('QTD000276','minor_salivary_gland'), ('QTD000356','blood')]:
        row = tissues[q]
        require((row['study_label'], row['sample_group'], row['quant_method']) == ('GTEx',group,'ge'), q)
    return xlsx, meta, tissues


def query_ot(cache, name, query):
    p = cache.get('OT_'+name+'.json', OT, query=query)
    obj = json.loads(p.read_text())
    require(not obj.get('errors') and obj.get('data'), name)
    return obj['data']


def disease_targets(cache):
    common = '{meta{dataVersion{month year iteration}} disease(efoId:"'+DISEASE+'"){id name '
    disease, versions = {}, set()
    ids, ambiguous = set(), set()
    page = 0
    while True:
        d = query_ot(cache, str(page), common +
                     'associatedTargets(page:{index:%d,size:500}){count rows{score target{id approvedSymbol tractability{label value modality}}}}}}' % page)
        require(d['disease']['id'] == DISEASE, 'OT disease')
        versions.add(json.dumps(d['meta']['dataVersion'], sort_keys=True))
        a = d['disease']['associatedTargets']
        for r in a['rows']:
            t = r['target']
            ids.add(t['id'])
            if t['approvedSymbol'] in disease:
                ambiguous.add(t['approvedSymbol'])
            disease[t['approvedSymbol']] = dict(**t, score=r['score'])
        page += 1
        if 500*page >= a['count']:
            break
    require(len(ids) == a['count'], 'Missing or duplicate target')
    for symbol in ambiguous:
        del disease[symbol]
    d = query_ot(cache, 'drugs', common + '''drugAndClinicalCandidates{count rows{id maxClinicalStage
        drug{id name mechanismsOfAction{rows{actionType targetName targets{approvedSymbol id}}}}
        clinicalReports{id trialPhase trialOverallStatus url}}}}}''')
    require(d['disease']['id'] == DISEASE, 'Wrong drug indication')
    versions.add(json.dumps(d['meta']['dataVersion'], sort_keys=True))
    drugs = d['disease']['drugAndClinicalCandidates']
    require(len(versions) == 1 and len(drugs['rows']) == drugs['count'], 'Inconsistent OT release')
    clinical = collections.defaultdict(list)
    for row in drugs['rows']:
        drug = row['drug']
        for mech in (drug.get('mechanismsOfAction') or {}).get('rows') or []:
            for target in mech.get('targets') or []:
                clinical[target['approvedSymbol']].append(dict(name=drug['name'], id=drug['id'],
                    stage=row['maxClinicalStage'], action=mech['actionType'],
                    reports=sorted({x['id'] for x in row['clinicalReports'] or []})))
    return d['meta']['dataVersion'], disease, clinical


def target_lookup(cache, disease, genes, version):
    # Query missing targets in batches so a missing disease score never implies no tractability.
    disease = disease.copy()
    # Renamed since the Olink panel. The ST10 annotation has the same stable gene ID.
    if 'IL33R' in disease and disease['IL33R']['id']=='ENSG00000115602':
        disease['IL1RL1'] = disease['IL33R']
    targets = {g:disease[g] for g in genes if g in disease}
    missing = sorted(set(genes)-set(disease))
    for i in range(0, len(missing), 10):
        group = missing[i:i+10]
        key = '_'.join(group)
        q = ' '.join('s%d:search(queryString:"%s",entityNames:["target"],page:{size:10,index:0}){hits{id name}}'
                     % (j,g) for j,g in enumerate(group))
        data = query_ot(cache, 'search_'+key, '{meta{dataVersion{month year iteration}} '+q+'}')
        require(data['meta']['dataVersion']==version, 'OT search release mismatch')
        ids = {}
        for j, g in enumerate(group):
            hits = [t for t in data[f's{j}']['hits'] if t['name']==g]
            if len(hits)==1:
                ids[g] = hits[0]['id']
        if ids:
            q = ' '.join('t%d:target(ensemblId:"%s"){id approvedSymbol tractability{label value modality}}'
                         % (j,ens) for j,ens in enumerate(ids.values()))
            data = query_ot(cache, 'targets_'+key, '{meta{dataVersion{month year iteration}} '+q+'}')
            require(data['meta']['dataVersion']==version, 'OT target release mismatch')
            for j, g in enumerate(ids):
                t = data[f't{j}']
                require(t['approvedSymbol']==g, 'OT symbol mismatch')
                targets[g] = dict(**t, score=None)
    return targets


def chrom(value):
    return str(value).removeprefix('chr').replace('X','23')


def load_index(path):
    # TBI linear offsets address 16 kb bins. Only valid for point features here.
    with gzip.open(path, 'rb') as f:
        def read(fmt):
            return struct.unpack('<'+fmt, f.read(struct.calcsize('<'+fmt)))
        require(f.read(4)==b'TBI\x01', 'Bad TBI magic')
        n, _, seq, beg, end, _, _, ln = read('8i')
        require((seq,beg,end)==(2,3,3), 'Unexpected Catalogue index')
        names = f.read(ln).decode().strip('\0').split('\0')
        require(n==len(names), 'TBI names')
        out = {}
        for name in names:
            for _ in range(read('i')[0]):
                f.read(16*read('Ii')[1])
            out[chrom(name)] = read(f"{read('i')[0]}Q")
    return out


def window(offsets, c, lo, hi):
    arr = offsets[c]
    a = min((lo-1)//16384, len(arr)-1)
    while a and not arr[a]:
        a -= 1
    v = arr[a]
    require(v, f'No starting bin {c} {lo}')
    # Read through the first record beyond the interval, even at a contig end.
    w = next((x for x in arr[(hi-1)//16384+1:] if x>v), None)
    if w is None:
        next_contig = list(offsets).index(c)+1
        w = next(x for x in list(offsets.values())[next_contig] if x>v)
    return (v >> 16, (w >> 16)+65535), v & 65535


def eqtl_jobs(cache, selected):
    jobs = []
    for src in [SAL, BLOOD]:
        q = src['url'].split('/')[-2]
        # Range extracts have no column names. Pin and check the first BGZF
        # block too, in particular the columns for ALT count and allele number.
        header = cache.get(q+'_header.bgzf.range', src['url'], interval=(0,65535))
        fields = zlib.decompress(header.read_bytes(),31).splitlines()[0].decode().split()
        expected = ('molecular_trait_id chromosome position ref alt variant ma_samples maf '
                    'pvalue beta se type ac an r2 molecular_trait_object_id gene_id median_tpm rsid')
        require(fields==expected.split(), f'Unexpected eQTL columns in {q}')
        idx = load_index(cache.get(q+'.all.tsv.gz.tbi', src['tbi_url']))
        for gene, (c, p) in selected.items():
            lo, hi = max(1,p-500000), p+500000
            span, skip = window(idx, c, lo, hi)
            name = f'{q}_{c}_{lo}_{hi}.bgzf.range'
            jobs.append((name, src['url'], span, skip, q, gene, c, lo, hi))
    def retrieve(job):
        name, url, span, *_ = job
        return cache.get(name, url, interval=span)
    with ThreadPoolExecutor(3) as pool:
        for job, path in zip(jobs, pool.map(retrieve, jobs)):
            yield (path, *job[3:])


def eqtl_rows(path, skip, ens, c, lo, hi):
    # Validate every used BGZF member's CRC and stop only after crossing the window.
    with path.open('rb') as f:
        pending = b''
        while len(head := f.read(18)) == 18:
            require(head[:4]==b'\x1f\x8b\x08\x04', path)
            size = int.from_bytes(head[16:18], 'little')+1
            block = head + f.read(size-18)
            if len(block)<size:
                break
            data = zlib.decompress(block, 31)
            lines = (pending+data[skip:]).split(b'\n')
            pending, skip = lines.pop(), 0
            for line in lines:
                trait, seq, pos, _ = line.split(b'\t',3)
                if chrom(seq.decode()) != c or int(pos)>hi:
                    return
                if int(pos)>=lo and trait==ens:
                    r = line.decode().rstrip().split('\t')
                    require(r[16]==ens.decode(), 'Inconsistent eQTL gene')
                    yield r
    raise ValueError(f'Window truncated in {path}')


ALIASES = {
    'CAMKK1':['CAMKKA','CaMKKalpha','CaMKK1','CaMKK-alpha','CaMKKα',
              'calcium/calmodulin dependent protein kinase kinase 1','rs753513'],
    'EIF2AK3':['PERK'], 'IL1RL1':['ST2','IL-33R'], 'IL31RA':['IL-31RA','IL31R'],
    'CD40LG':['CD154','CD40L'], 'TNFSF13B':['BAFF','BLyS'], 'TNFRSF13C':['BAFFR','BAFF-R'],
    'TNFRSF13B':['TACI'], 'TNFRSF17':['BCMA'], 'MS4A1':['CD20'], 'FCGRT':['FcRn'],
    'IL6R':['IL-6R'], 'SH2B3':['LNK'], 'MUC16':['CA125'], 'METAP2':['MetAP-2'],
    'SDC4':['syndecan-4'], 'CTLA4':['CTLA-4'], 'ACY1':['aminoacylase 1'],
    'IDUA':['alpha-L-iduronidase'], 'BACH1':['BTB and CNC homology 1'],
    'AMBN':['ameloblastin'], 'MAP4K5':['KHS1'], 'CAMKK2':['CAMKKB']
}


def literature(cache, gene):
    tokens = [gene, *ALIASES.get(gene, [])]
    expression = ' OR '.join('TITLE_ABS:"'+x+'"' for x in tokens)
    query = '(TITLE_ABS:Sjogren* OR TITLE_ABS:Sjögren* OR TITLE_ABS:"sicca syndrome") AND ('+expression+')'
    url = 'https://www.ebi.ac.uk/europepmc/webservices/rest/search?' + urlencode(
        {'query':query, 'format':'json', 'pageSize':10})
    obj = json.loads(cache.get(f'EPMC_{gene}.json', url).read_text())
    require(obj['request']['queryString']==query, gene)
    return dict(search_terms=tokens, title_abstract_hits=obj['hitCount'],
                records=[{k:r.get(k) for k in ('title','id','source','doi','pubYear')}
                         for r in obj['resultList']['result']])


CODING = set('missense_variant stop_gained stop_lost start_lost inframe_insertion '
             'inframe_deletion frameshift_variant splice_donor_variant splice_acceptor_variant '
             'protein_altering_variant'.split())
ST10_N = 52363  # Sun et al., Nature 2023, combined GWAS after QC


def mhc(c, pos):
    return c=='6' and 25000000<=pos<=34000000


def exposures(path):
    import openpyxl
    book = openpyxl.load_workbook(path, read_only=True, data_only=True)

    def rows(sheet, first, width):
        for row in book[sheet].iter_rows(min_row=first, max_col=width, values_only=True):
            if row[0] is not None:
                yield ['' if x is None else str(x) for x in row]

    panel = {g for r in rows('ST3', 3, 5) for g in (r[2],r[4])}
    ld = collections.defaultdict(list)
    cs = collections.defaultdict(list)
    members = collections.defaultdict(list)
    st15 = collections.defaultdict(dict)
    for pid, lead, pav, same, r2, consequence, _ in rows('ST14',4,7):
        ld[pid].append((lead,pav,same,float(r2),consequence))
    for r in rows('ST15',5,18):
        if r[15]=='cis':
            st15[r[8]][r[7], r[0]] = r[16]
    for pid, lead, count, pip, variants, effects in rows('ST17',5,6):
        # Column B identifies the credible set's top variant. Every column E
        # variant is a PAV, including those in sets headed by a different SNP.
        ids = [v.strip() for v in variants.split(',')]
        changes = [s.strip() for s in effects.split(',')]
        require(len(ids)==len(changes)==int(count) and all(ids), f'ST17 count mismatch {pid} {lead}')
        cs[pid,lead].append((ids,effects,float(pip)))
        for variant, change in zip(ids,changes):
            members[pid,variant].append((lead,change))
    out = []
    for r in rows('ST10',6,21):
        if r[16]!='cis':
            continue
        v,c,p,_,_,_,m,pid,g,uni,rs,af,b,s,logp,_,_,cis,annot,ens,impact = r
        c, p, af, b, s, logp = chrom(c), int(p), float(af), float(b), float(s), float(logp)
        c37,p37,oa,ea = v.split(':')[:4]
        require(chrom(c37)==c and 0<af<1 and s>0 and ea!=oa and set(ea+oa)<=set('ACGT'), v)
        require(mhc(c,p)==bool(int(m)), 'MHC region conflict')
        ids = {f'{c37}:{p37}_{oa}_{ea}'}
        if rs.startswith('rs'):
            ids.add(rs)
        linked = [x for x in ld[pid] if x[0] in ids or x[1] in ids]
        credible = cs[pid,v]
        direct17 = members.get((pid,v), [])
        coding = annot in cis.split(',') and bool(set(impact.split(',')) & CODING)
        direct = any(x[1] in ids for x in linked) or bool(direct17) or coding
        pav = direct or bool(linked or credible)
        out.append(dict(gene=g,tissue='plasma',chr=c,pos_grch38=p,effect_allele=ea,other_allele=oa,
            eaf=af,beta_exp=b,se_exp=s,n_exp=ST10_N,F=(b/s)**2,neg_log10_p_exp=logp,
            rsid_exp=rs,variant_hg37=v,protein_id=pid,uniprot=uni,cis_gene=cis,
            in_mhc=mhc(c,p),pav_flag=pav,pav_direct=direct,st10_coding=coding,
            st10_annotation=annot,st10_consequence=impact,st10_ensembl=ens,
            st14_pav='|'.join(f'{x[1]}@{x[3]}' for x in linked),
            st14_ld=any(x[0] in ids and x[2]=='0' for x in linked),
            st17_cs='|'.join(f'{x[1]}@{x[2]}' for x in credible),
            st17_lead_pav=any(v in x[0] for x in credible),
            st17_member_pav=bool(direct17),
            st17_member_top=','.join(top for top,_ in direct17),
            st17_member_effect=','.join(change for _,change in direct17),
            st15_cis_assay=g in st15,st15_same_protein_id=any(k[0]==pid for k in st15.get(g,{})),
            st15_same_signal=st15.get(g,{}).get((pid,v)),
            palindromic=ea+oa in ('AT','TA','CG','GC')))
    book.close()
    require(set(st15)<={x['gene'] for x in out}, 'Uncovered ST15 cis assay')
    multiplicity = collections.Counter((x['chr'],x['pos_grch38']) for x in out)
    for x in out:
        x['shared_or_multiallelic_lead'] = multiplicity[x['chr'],x['pos_grch38']]>1
        x['ld_ambiguity'] = (x['in_mhc'] or x['st14_ld'] or bool(x['st17_cs'] and not x['st17_lead_pav'])
                             or (x['st17_member_pav'] and not x['st17_lead_pav'])
                             or x['shared_or_multiallelic_lead'] or '_' in x['gene'])
    return out, panel


def tabix_leads(path, leads):
    contigs = subprocess.check_output(['tabix','--verbosity','2','-l',path], text=True).splitlines()
    d = collections.defaultdict(list)
    coords = {(int(x['chr']),x['pos_grch38']) for x in leads if x['chr'] in contigs}
    with tempfile.TemporaryDirectory() as folder:
        tsv = Path(folder)/'regions.tsv'
        tsv.write_text(''.join(f'{c}\t{p}\t{p}\n' for c,p in sorted(coords)))
        data = subprocess.check_output(['tabix','--verbosity','2','-R',tsv,path],text=True)
        for r in csv.reader(data.splitlines(),delimiter='\t'):
            key = chrom(r[0]),int(r[1])
            require((int(key[0]),key[1]) in coords, 'Unexpected GWAS coordinate')
            d[key].append(r)
    return d,contigs


def outcome(r, replication, fg):
    if replication:
        odds,hi,lo = map(float,(r[4],r[9],r[10]))
        require(0<lo<=odds<=hi and lo<hi, 'Invalid MVP CI')
        b = math.log(odds)
        s = float(r[5]) if r[5]!='NA' else (math.log(hi)-math.log(lo))/3.92
        af,p = float(r[6]),float(r[7])
        cases,controls = int(r[14]),int(r[16])
        require(cases+controls==int(r[12]), 'MVP sample sizes')
        ea,oa,rs = r[2],r[3],r[8]
        se_method = 'log_95CI_width/3.92' if r[5]=='NA' else 'reported'
    else:
        b,s,af,p = map(float,(r[8],r[9],r[10],r[6]))
        ea,oa,rs = r[3],r[2],r[4]
        cases,controls = fg['num_cases'],fg['num_controls']
        se_method = 'reported'
    require(all(map(math.isfinite,(af,b,s,p))) and 0<af<1 and s>0 and 0<=p<=1, 'Invalid GWAS value')
    return dict(ea_out_raw=ea,oa_out_raw=oa,rsid_out=rs,eaf_out_raw=af,beta_out_raw=b,se_out=s,
                se_method=se_method,p_out_source=p,n_cases=cases,n_controls=controls,
                n_out=4*cases*controls/(cases+controls),n_out_total=cases+controls)


def harmonize(x, raw, replication, meta):
    a,b = x['effect_allele'],x['other_allele']
    direct, reverse = [], []
    comp = str.maketrans('ACGT','TGCA')
    for r in raw:
        ea,oa,rs = (r[2],r[3],r[8]) if replication else (r[3],r[2],r[4])
        if (ea,oa) in ((a,b),(b,a)):
            direct.append((r,1 if ea==a else -1))
        elif len(a)==len(b)==1 and x['rsid_exp'].startswith('rs') and x['rsid_exp'] in rs.split(','):
            # Never rescue a different alternate allele by a strand change at an indel.
            e,o = ea.translate(comp),oa.translate(comp)
            if (e,o) in ((a,b),(b,a)):
                reverse.append((r,1 if e==a else -1))
    matches = direct or reverse
    if not matches:
        return 'allele_mismatch', None
    if len(matches)>1 or (reverse and not direct and len(raw)>1):
        return 'ambiguous_alleles', None
    r, sign = matches[0]
    try:
        y = outcome(r,replication,meta)
    except (ValueError,ZeroDivisionError,OverflowError):
        return 'invalid_summary', None
    af = y['eaf_out_raw'] if sign==1 else 1-y['eaf_out_raw']
    fx = x['eaf']
    if x['palindromic'] and (max(min(fx,1-fx),min(af,1-af))>=.42 or abs(fx+af-1)<=abs(fx-af)):
        return 'ambiguous_palindrome', None
    if abs(af-fx)>.10:
        return 'frequency_mismatch', None
    rs = next((v for v in [x['rsid_exp'], *y['rsid_out'].split(',')] if re.fullmatch('rs[0-9]+',v)),
              f"chr{x['chr']}:{x['pos_grch38']}:{b}:{a}")
    y.update(beta_out=sign*y['beta_out_raw'],eaf_out=af,delta_eaf=abs(af-fx),rsid=rs,
             strand_flip=not direct,swapped=sign==-1,
             rsid_concordant=x['rsid_exp'] in y['rsid_out'].split(',') and x['rsid_exp'].startswith('rs'))
    aligned = dict(**x,**y)
    if not direct:
        aligned.update(effect_allele=a.translate(comp), other_allele=b.translate(comp))
    return 'harmonized',aligned


def normal(z):
    return max(1e-300, math.erfc(abs(z)/math.sqrt(2)))


def direction(rows, enrolled=False, total=False):
    def r2(trait):
        total_r2 = 0.
        sizes = []
        for r in rows:
            n = (SPEC['n_exp_default'] if enrolled else r['n_exp']) if trait=='exp' else (
                r['n_out_total' if total else 'n_out'])
            z2 = (r['beta_'+trait]/r['se_'+trait])**2
            total_r2 += z2/(z2+n-2)
            sizes.append(n)
        return min(.999999,max(1e-15,total_r2)), min(sizes)
    (x,nx),(y,ny) = r2('exp'),r2('out')
    z = (math.atanh(math.sqrt(x))-math.atanh(math.sqrt(y)))/math.sqrt(1/(nx-3)+1/(ny-3))
    return dict(r2_exp=x,r2_out=y,steiger_z=z,steiger_p=normal(z),steiger_pass=x>y)


def mr(rows):
    m = len(rows)
    f = [r['F'] for r in rows]
    d = dict(gene=rows[0]['gene'],tissue='plasma',n_snps=m,min_f_stat=min(f),mean_f_stat=sum(f)/m,
             loo_estimable=m>=2,median_egger_min_snps_met=m>=3,
             beta_weighted_median=None,beta_egger=None,egger_intercept=None,egger_intercept_p=None,
             method_primary='wald_ratio' if m==1 else 'ivw',
             instruments=[r['rsid'] for r in rows],
             steiger_pass_enrolled=direction(rows,enrolled=True)['steiger_pass'],
             steiger_pass_total_n=direction(rows,total=True)['steiger_pass'],**direction(rows))
    for key in ('in_mhc','pav_flag','pav_direct','ld_ambiguity','shared_or_multiallelic_lead'):
        d[key] = any(r[key] for r in rows)
    if m==1:
        x = rows[0]
        beta, se = x['beta_out']/x['beta_exp'], x['se_out']/abs(x['beta_exp'])
        se_re, q, qp, loo = se,0.,1.,[beta]
    else:
        import numpy as np
        from scipy.stats import chi2,t
        x,y,s = np.array([(r['beta_exp'],r['beta_out'],r['se_out']) for r in rows]).T
        y *= np.sign(x)
        x = np.abs(x)
        w = s**-2
        precision = w*x*x
        ratios = y/x
        beta = float(np.average(ratios,weights=precision))
        se = float(precision.sum()**-.5)
        q = float(w @ (y-beta*x)**2)
        qp = max(1e-300,float(chi2.sf(q,m-1)))
        se_re = se*math.sqrt(max(1,q/(m-1)))
        loo = [float(np.average(np.delete(ratios,i),weights=np.delete(precision,i))) for i in range(m)]
        if m>=3:
            order = ratios.argsort(kind='stable')
            weights = precision[order]
            centers = (weights.cumsum()-.5*weights)/weights.sum()
            d['beta_weighted_median'] = float(np.interp(.5,centers,ratios[order]))
            design = np.column_stack((np.ones(m),x))/s[:,None]
            coef,_,rank,_ = np.linalg.lstsq(design,y/s,rcond=None)
            if rank==2:
                scale = max(1,float(np.sum((y/s-design@coef)**2))/(m-2))
                cov = np.linalg.inv(design.T@design)*scale
                p = max(1e-300,float(2*t.sf(abs(coef[0])/math.sqrt(cov[0,0]),m-2)))
                d.update(egger_intercept=float(coef[0]),beta_egger=float(coef[1]),egger_intercept_p=p)
    d.update(beta_ivw=beta,se_ivw_fixed=se,se_ivw_re=se_re,cochran_q=q,cochran_q_p=qp,
             p_ivw_fixed=normal(beta/se),p_ivw_re=normal(beta/se_re),
             loo_min_beta=min(loo),loo_max_beta=max(loo),ci95_log_or=[beta-1.96*se_re,beta+1.96*se_re])
    return d


def bh(genes):
    ordered = sorted(genes.values(),key=lambda d:(d['p_ivw_re'],d['gene']))
    q = 1.
    for rank in range(len(ordered),0,-1):
        r = ordered[rank-1]
        q = min(q,len(ordered)*r['p_ivw_re']/rank)
        r.update(fdr_q=q, rank=rank, eligible_hit=q<.05 and r['steiger_pass'])
    return {r['gene']:r for r in ordered}


def scan(path, leads, meta, replication):
    table, contigs = tabix_leads(path, leads)
    instruments, reasons = collections.defaultdict(list), collections.defaultdict(list)
    attrition = collections.Counter()
    for x in leads:
        c,p,g = x['chr'],x['pos_grch38'],x['gene']
        raw = table[c,p]
        y = None
        if x['neg_log10_p_exp']<=-math.log10(1.7e-11):
            reason = 'exposure_p'
        elif x['F']<SPEC['min_f_stat']:
            reason = 'weak_instrument'
        elif c not in contigs:
            reason = 'chromosome_unavailable'
        elif not raw:
            reason = 'position_absent'
        else:
            reason,y = harmonize(x,raw,replication,meta)
        if y is not None:
            y.update(direction([y]))
            if any(v['pos_grch38']==p and v['chr']==c for v in instruments[g]):
                raise ValueError(f'Unresolved multi-allelic instrument for {g}')
            instruments[g].append(y)
        else:
            reasons[g].append(reason)
        attrition[reason]+=1
        x['mvp_status' if replication else 'finngen_status'] = reason
    # Include every harmonized test in the BH denominator even if direction fails.
    # Apply the Steiger gate to eligibility for discovery, replication and prioritization.
    results = bh({g:mr(group) for g,group in instruments.items()})
    untested = {g:sorted(set(reasons[g])) for g in sorted(reasons.keys()-results.keys())}
    require(len(untested)+len(results)==len({r['gene'] for r in leads}), 'Missing assay')
    return results, instruments, untested, dict(attrition)


def cross_check(discovery,replication,fg_rows,mvp_rows):
    def signals(group):
        return {r['variant_hg37'] for r in group}
    n = sum(r['eligible_hit'] for r in discovery.values())
    for g,d in discovery.items():
        r = replication.get(g)
        comparable = r is not None and signals(fg_rows[g])==signals(mvp_rows[g])
        concordant = d['beta_ivw']*r['beta_ivw']>0 if comparable else None
        nominal = bool(concordant and d['steiger_pass'] and r['steiger_pass'] and r['p_ivw_re']<.05)
        d.update(mvp_same_instruments=comparable,mvp_direction_concordant=concordant,
                 mvp_nominal_concordant=nominal,replicated=bool(nominal and d['eligible_hit'] and
                 r['p_ivw_re']<.05/n))
        if r:
            r.update(finngen_same_instruments=comparable,finngen_direction_concordant=concordant,
                     replicated=d['replicated'])


def sensitivity(discovery, replication, fg, mvp, priority):
    """Restrict whole assays and recompute both BH families without changing primary ranks."""
    filters = {
        'delta_eaf_at_most_0_05': lambda x: x['delta_eaf']<=.05,
        'exclude_palindromes': lambda x: not x['palindromic'],
        'snv_only': lambda x: len(x['effect_allele'])==len(x['other_allele'])==1,
        'concordant_rsid_only': lambda x: x['rsid_concordant'],
        'exclude_mhc': lambda x: not x['in_mhc'],
        'exclude_mhc_and_pav': lambda x: not (x['in_mhc'] or x['pav_flag']),
    }
    scenarios = {}
    for name,keep in filters.items():
        d,r = [bh({g:dict(rec) for g,rec in results.items() if all(map(keep,groups[g]))})
               for results,groups in ((discovery,fg),(replication,mvp))]
        cross_check(d,r,fg,mvp)
        hits = [g for g in d if d[g]['eligible_hit']]
        scenarios[name] = dict(
            finngen_tested=len(d),mvp_tested=len(r),
            paired_passing=sum(x['steiger_pass'] and x['mvp_same_instruments'] and r[g]['steiger_pass']
                               for g,x in d.items()),
            finngen_hits=hits,non_mhc_hits=[g for g in hits if not d[g]['in_mhc']],
            nominally_concordant_hits=[g for g in hits if d[g]['mvp_nominal_concordant']],
            replicated_hits=[g for g in hits if d[g]['replicated']],
            finngen_q={g:d[g]['fdr_q'] for g in priority if g in d},
            mvp_q={g:r[g]['fdr_q'] for g in priority if g in r})
    return scenarios


def tsv_write(path, rows):
    with path.open('w',newline='') as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]),delimiter='\t',lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)


def json_write(path, obj):
    path.write_text(json.dumps(obj,indent=2,allow_nan=False,ensure_ascii=False)+'\n')


def fulltext_check(cache, gene):
    terms = ' OR '.join('"'+x+'"' for x in [gene,*ALIASES.get(gene,[])])
    q = '(TITLE_ABS:Sjogren* OR TITLE_ABS:Sjögren* OR TITLE_ABS:"sicca syndrome") AND ('+terms+')'
    url = 'https://www.ebi.ac.uk/europepmc/webservices/rest/search?'+urlencode(
        dict(query=q,format='json',pageSize=100))
    result = json.loads(cache.get(f'EPMC_mentions_{gene}.json',url).read_text())
    require(result['request']['queryString']==q, gene)
    return dict(mentions=result['hitCount'],
                references=[r.get('doi') or r.get('id') for r in result['resultList']['result']])


def locus_variants(raw, is_eqtl, c):
    # Collapse rsID aliases only for identical effects and frequencies.
    data, conflicts = {}, set()
    for r in raw:
        if is_eqtl:
            key = (chrom(r[1]),int(r[2]),r[3],r[4])
            vals, rs = r[9:11]+r[12:14], r[18]
        else:
            key = (chrom(r[0]),int(r[1]),r[2],r[3])
            vals, rs = r[8:11], r[4]
        require(c==key[0], 'Mixed chromosome')
        try:
            b,s,*freq = map(float,vals)
            af = freq[0]/freq[1] if is_eqtl else freq[0]
        except (ZeroDivisionError, ValueError):
            continue
        if not (math.isfinite(b) and math.isfinite(s) and s>0 and 0<af<1):
            continue
        if is_eqtl:
            require(abs(min(af,1-af)-float(r[7]))<1e-5, f'GTEx AC/AN and MAF disagree at {key}')
        value = (b,s,af)
        if key in data and data[key][:3]!=value:
            conflicts.add(key)
        else:
            data[key] = (*value,rs)
    for k in conflicts:
        data.pop(k)
    return data


def coloc(rows, p12=1e-5):
    import numpy as np
    from scipy.special import logsumexp
    def log_bf(trait, variance):
        b,s = np.array([(r['beta_'+trait],r['se_'+trait]) for r in rows]).T
        return .5*((b/s)**2*variance/(variance+s*s)-np.log1p(variance/(s*s)))
    x = log_bf('exp',SPEC['coloc_w1'])
    y = log_bf('out',SPEC['coloc_w2'])
    # Sum i != j in log space instead of subtracting nearly equal evidences.
    left = np.r_[-np.inf,np.logaddexp.accumulate(y[:-1])]
    right = np.r_[np.logaddexp.accumulate(y[:0:-1])[::-1],-np.inf]
    l3 = logsumexp(x+np.logaddexp(left,right))
    log_weights = np.log([1,1e-4,1e-4,1e-8,p12])+[0,logsumexp(x),logsumexp(y),l3,logsumexp(x+y)]
    pp = np.exp(log_weights-logsumexp(log_weights))
    require(abs(pp.sum()-1)<1e-9, 'Coloc normalization')
    return {f'PP_H{i}':float(v) for i,v in enumerate(pp)}


def colocalize(cache, targets, tissues, fg_rows, fg_path, genes, output):
    selected = {}
    require(set(genes)<=targets.keys(), 'Unmapped priority gene')
    for g in genes:
        lead, = fg_rows[g]
        selected[g] = (lead['chr'],lead['pos_grch38'])
    results, missing = [], []
    with (output/'coloc_loci.tsv').open('w',newline='') as f:
        writer = None
        for path,skip,q,g,c,lo,hi in eqtl_jobs(cache,selected):
            ens = targets[g]['id']
            e = locus_variants(eqtl_rows(path,skip,ens.encode(),c,lo,hi), True,c)
            raw = subprocess.check_output(['tabix','--verbosity','2',fg_path,f'{c}:{lo}-{hi}'],text=True)
            y = locus_variants(csv.reader(raw.splitlines(),delimiter='\t'),False,c)
            shared = sorted(e.keys()&y.keys())
            lead, = fg_rows[g]
            key = (c,lead['pos_grch38'],lead['oa_out_raw'],lead['ea_out_raw'])
            label = tissues[q]['sample_group']
            info = dict(gene=g,ensembl=ens,tissue=label,dataset=q,n_tissue=int(tissues[q]['sample_size']),
                        lead_rsid=lead['rsid'],lead_ref=key[2],lead_alt=key[3],
                        pav_flag=lead['pav_flag'],ld_ambiguity=lead['ld_ambiguity'],
                        chr=c,lo=lo,hi=hi,lead=key[1],lead_present=key in shared,in_mhc=lead['in_mhc'],
                        n_eqtl=len(e),n_fg=len(y),n_snps_coloc=len(shared))
            if len(shared)<SPEC['min_coloc_snps']:
                missing.append(dict(**info, reason='insufficient_shared_variants'))
                continue
            rows = []
            for k in shared:
                _,pos,ref,alt = k
                be,se,af,rs = e[k]
                by,sy,fy,ry = y[k]
                rows.append(dict(gene=g,tissue=label,dataset=q,ensembl=ens,chr=c,pos_grch38=pos,
                    effect_allele=alt,other_allele=ref,rsid=rs,rsid_out=ry,eaf=af,eaf_out=fy,
                    beta_exp=be,se_exp=se,beta_out=by,se_out=sy))
            if writer is None:
                writer = csv.DictWriter(f,fieldnames=list(rows[0]),delimiter='\t',lineterminator='\n')
                writer.writeheader()
            writer.writerows(rows)
            clean = [r for r in rows if len(r['effect_allele'])==len(r['other_allele'])==1 and
                     abs(r['eaf']-r['eaf_out'])<=.1]
            sens = coloc(clean)['PP_H4'] if len(clean)>=SPEC['min_coloc_snps'] else None
            results.append(dict(**info,**coloc(rows),PP_H4_p12_1e_minus6=coloc(rows,1e-6)['PP_H4'],
                                n_snv_eaf10=len(clean),PP_H4_snv_eaf10=sens))
    both = [g for g,n in collections.Counter(r['gene'] for r in results).items() if n==2]
    independent_windows = []
    for c,p in sorted(selected[g] for g in both):
        if not independent_windows or c!=independent_windows[-1][0] or p-independent_windows[-1][1]>1000000:
            independent_windows.append((c,p))
    require(len(independent_windows)>=SPEC['min_coloc_loci'],'Too few distinct paired windows')
    return results,missing,len(independent_windows)


def prior_reviews(cache, symbols):
    scopes = {
        'proteomic_MR':'(TITLE_ABS:"Mendelian randomization" OR TITLE_ABS:"Mendelian randomisation") '
                       'AND (TITLE_ABS:proteom* OR TITLE_ABS:pQTL* OR TITLE_ABS:"plasma proteins")',
        'CAMKK1_specific':'("CAMKK1" OR "rs753513" OR "CAMKKA" OR "CaMKKalpha")'
    }
    out, ids = {}, []
    for scope, terms in scopes.items():
        query = '(TITLE_ABS:Sjogren* OR TITLE_ABS:Sjögren* OR TITLE_ABS:"sicca syndrome") AND '+terms
        url = 'https://www.ebi.ac.uk/europepmc/webservices/rest/search?'+urlencode(
            dict(query=query,format='json',pageSize=100))
        obj = json.loads(cache.get(f'EPMC_scope_{scope}.json',url).read_text())
        require(obj['request']['queryString']==query,scope)
        records = obj['resultList']['result']
        available = [r['pmcid'] for r in records if r.get('isOpenAccess')=='Y' and r.get('pmcid')]
        ids.extend(available)
        out[scope] = dict(hits=obj['hitCount'],open_access_pmc=available,
                          references=[r.get('doi') or r.get('id') for r in records])

    # Check actual article text as well as the broader Europe PMC index.
    # Search terms may also occur in annotations or supplementary files.
    ids = list(dict.fromkeys(ids))
    require(ids and all(re.fullmatch('PMC[0-9]+',i) for i in ids), 'Missing PMC identifiers')
    url = ('https://eutils.ncbi.nlm.nih.gov/entrez/eutils/efetch.fcgi?db=pmc&id='+
           ','.join(i[3:] for i in ids)+'&retmode=xml')
    articles = ET.parse(cache.get('PMC_prior_art.xml', url)).getroot()
    matched = {g:[] for g in symbols}
    checked = set()
    patterns = {g:re.compile(r'(?<!\w)(?:'+'|'.join(map(re.escape,[g,*ALIASES.get(g,[])]))+r')(?!\w)',re.I)
                for g in symbols}
    for article in articles.findall('article'):
        pid = article.findtext("./front/article-meta/article-id[@pub-id-type='pmcid']")
        require(pid in ids and article.find('body') is not None, 'Missing PMC article body')
        checked.add(pid)
        body = ' '.join(' '.join(element.itertext()) for section in (
            './front/article-meta/title-group','./front/article-meta/abstract','body')
            for element in article.findall(section))
        for gene,pattern in patterns.items():
            if pattern.search(body):
                matched[gene].append(pid)
    require(checked==set(ids), 'Incomplete PMC retrieval')
    out['full_text'] = dict(pmcids=sorted(checked),mentions_by_target=matched)
    return out


def mr_mentions(cache, gene):
    terms = ' OR '.join('"'+x+'"' for x in [gene,*ALIASES.get(gene,[])])
    q = ('(TITLE_ABS:Sjogren* OR TITLE_ABS:Sjögren* OR TITLE_ABS:"sicca syndrome") AND '
         '("mendelian randomization" OR "mendelian randomisation" OR pQTL*) AND ('+terms+')')
    url = 'https://www.ebi.ac.uk/europepmc/webservices/rest/search?'+urlencode(
        dict(query=q,format='json',pageSize=100))
    result = json.loads(cache.get(f'EPMC_MR_{gene}.json',url).read_text())
    require(result['request']['queryString']==q,gene)
    return dict(hits=result['hitCount'],references=[r.get('doi') or r.get('id')
                                                    for r in result['resultList']['result']])


def summarize_mr(r):
    if r is None:
        return None
    return {k:r[k] for k in ('beta_ivw','ci95_log_or','p_ivw_re','fdr_q','steiger_pass',
            'in_mhc','pav_flag','ld_ambiguity','instruments','replicated') if k in r}


def audit(cache, priority, targets, drugs, discovery, replication, coloc_res,
          exposures_all, panel, untested, rep_untested, reviews):
    evidence, classified, clinical = {}, [], []
    strong = {'Approved Drug','Advanced Clinical','Phase 1 Clinical','High-Quality Ligand',
              'High-Quality Pocket','Structure with Ligand'}
    for g in dict.fromkeys(priority+CLINICAL):
        d,r = discovery.get(g),replication.get(g)
        leads = [x for x in exposures_all if x['gene']==g]
        associations, agents, papers = [], [], {}
        tractable = False
        for symbol in g.split('_'):
            t = targets[symbol]
            tract = [x for x in t['tractability'] or [] if x['value']]
            tractable |= any(x['label'] in strong and x['modality'] in ('AB','SM','OC') for x in tract)
            associations.append(dict(ensembl=t['id'],symbol=t['approvedSymbol'],disease_score=t['score'],
                                     tractability=[x['modality']+':'+x['label'] for x in tract]))
            agents.extend(drugs.get(t['approvedSymbol'],[]))
            papers[symbol] = literature(cache,symbol)
            papers[symbol]['pmc_text_mentions'] = reviews['full_text']['mentions_by_target'][symbol]
        if not leads:
            status = 'no_significant_ST10_cis' if g in panel else 'not_in_ST3_panel'
        elif not d:
            status = 'no_discovery_instrument'
        elif not d['steiger_pass']:
            status = 'direction_failed'
        elif d['eligible_hit']:
            status = 'replicated' if d['replicated'] else 'discovery_only'
        elif d['p_ivw_re']<.05:
            status = 'nominal_only'
        else:
            status = 'no_discovery_support'
        rec = dict(gene=g,assessment=status,pursued=g in CLINICAL,tractable=tractable,
                   same_instruments=d['mvp_same_instruments'] if d else None,
                   nominal_concordance=d['mvp_nominal_concordant'] if d and d['mvp_same_instruments'] else None,
                   in_mhc=any(x['in_mhc'] for x in leads),pav_flag=any(x['pav_flag'] for x in leads),
                   ld_ambiguity=any(x['ld_ambiguity'] for x in leads),
                   st10_protein_ids=sorted({x['protein_id'] for x in leads}),
                   opentargets=associations,disease_drug_candidates=agents,literature=papers,
                   discovery=summarize_mr(d),replication=summarize_mr(r),
                   finngen_exclusions=untested.get(g,[]),mvp_exclusions=rep_untested.get(g,[]),
                   coloc_lead_present={x['tissue']:x['lead_present'] for x in coloc_res if x['gene']==g},
                   coloc_pp_h4={x['tissue']:x['PP_H4'] for x in coloc_res if x['gene']==g})
        if g in priority:
            if rec['in_mhc'] or rec['pav_flag']:
                rec['novelty_status'] = 'mhc_or_pav_confounded'
            else:
                paper = papers[g]
                paper['broader_search'] = fulltext_check(cache,g)
                paper['mr_search'] = mr_mentions(cache,g)
                known = bool(agents or associations[0]['disease_score'] is not None)
                if (not known and tractable and not d['ld_ambiguity'] and
                    not paper['title_abstract_hits'] and not paper['mr_search']['hits'] and
                    not paper['pmc_text_mentions']):
                    rec['novelty_status'] = 'unreported_druggable'
                elif known and d['p_ivw_re']<.05 and paper['title_abstract_hits']:
                    rec['novelty_status'] = 'reported_corroborated'
            if 'novelty_status' in rec:
                classified.append(rec)
        evidence[g] = rec
    for g in CLINICAL:
        clinical.append(evidence[g])
    return classified,clinical,evidence


METHODS = {
    'unit':'ST10 plasma assay target. The ID embeds hg37 coordinates. Use GENPOS hg38, A1 as effect, '
           'A0 as other. ST15 is an overlapping discovery sample and adds no new target symbol to ST10. '
           'Record exact ProteinID overlap separately because TNF has a different assay in ST15.',
    'sample_sizes':'Sun et al. doi:10.1038/s41586-023-06592-6 report 54,219 enrolled and up to '
                   '52,363 for the combined ST10 GWAS. Use the latter and show enrollment sensitivity. '
                   'Use 4*cases*controls/total for binary outcomes, with total N sensitivity.',
    'qc':'P<1.7e-11, F>=10, unique allelic match, absolute aligned frequency difference <=0.10. '
         'For palindromes require both MAFs <0.42 and frequency support for the forward orientation. '
         'Complement only unique SNPs with the same rsID. Use a coordinate key when both rsIDs are missing.',
    'pav':'Match within ProteinID. Direct evidence includes an ST14 PAV ID, any ST17 column E member '
          'matching the full hg37 variant ID, or an ST10 coding consequence in the cis gene. '
          'Also flag ST14 linked leads and ST17 column B top variants of PAV-containing credible sets. '
          'Flag shared coordinates, composite assays, MHC and indirect set membership for LD ambiguity. '
          'These are risk flags. They cannot establish an epitope artifact or rule one out.',
    'mr':'Log odds per higher plasma assay unit. Wald or inverse-variance regression with multiplicative '
         'overdispersion bounded below at one. Report Q, leave-one-out range and, for >=3 variants, '
         'weighted median and MR-Egger. A single-variant leave-one-out range repeats its Wald slope by convention.',
    'multiple_testing':'BH on all harmonized assay tests within each outcome before Steiger filtering. '
                       'Use summed z^2/(z^2+N-2) and require exposure R2 > outcome R2 for inference.',
    'sensitivity':'Exploratory restrictions retain a whole assay if all its instruments pass. Recalculate '
                  'BH separately in each subset. Show adjusted P for retained primary top 30 targets. '
                  'Only the original full screen determines the primary hits and prioritization.',
    'replication':'Independent MVP EUR scan. Require identical ST10 variant sets, directionality in both, '
                  'same slope sign and two-sided P<0.05 divided by the number of eligible discovery hits. '
                  'Nominal concordance is separate. Log OR with missing SE recovered from log CI width / 3.92. '
                  'The primary MR P can differ from the source test. Preserve both.',
    'coloc':'Top 30 direction-passing FinnGen results by MR P plus all testable clinical targets. '
            'Skip composite assays without a single gene mapping. Compare GTEx expression against FinnGen '
            'over the complete +/-500 kb window around the lead. Intersect by GRCh38 chr/pos/ref/alt '
            'without P filtering. Priors p1=p2=1e-4, p12=1e-5. Also report p12=1e-6 and SNVs with '
            'absolute AF difference <=0.10. PP.H4 measures expression/disease sharing, not protein mediation.',
    'novelty':'Top 30 and clinical panel checked against the MONDO disease list, indication-specific drugs, '
              'target tractability and Europe PMC. For unconfounded top 30 also search indexed mentions and '
              'MR or pQTL co-mentions. Unreported_druggable requires drug/clinical, structure or high-quality '
              'ligand/pocket evidence, no disease association or drug, no title/abstract co-mention and no '
              'MR search hit, and no literal symbol or alias in the title, abstract or body of open-access '
              'PMC articles from the two scope searches. This is limited to the cached records. Other indexed '
              'mentions remain available for review. The search does not exclude prior results in supplements. '
              'Reported_corroborated denotes an OT link, a title/abstract co-mention and nominal discovery '
              'support only. Check the assessment and replication fields separately. Null or unavailable MR '
              'cannot establish clinical_refuted. Keep inconclusive records in target_evidence.'
}

LIMITS = ('This observational prioritization depends on instrument relevance, independence and exclusion '
          'restrictions. Single cis instruments generally preclude pleiotropy tests. MHC LD, epitope-binding '
          'artifacts, ancestry, sample ascertainment, winner’s curse and ICD or phecode sicca definitions '
          'may distort estimates relative to clinically classified Sjögren’s. Steiger uses an effective-N '
          'approximation, not liability-scale variance. GTEx sample size and single-causal-variant assumptions '
          'limit ABF resolution. Weak sharing does not exclude a biological effect. Literature searches can '
          'miss synonyms, supplements and recent reports. Validate with orthogonal protein assays, fine mapping, '
          'independent clinical cohorts, salivary and immune-cell perturbations and randomized trials before '
          'drawing therapeutic conclusions.')


def run(cache, output):
    output.mkdir(parents=True,exist_ok=True)
    xlsx,meta,tissues = sources(cache)
    fg_path,mvp_path = cache.gwas()
    print('Verified GWAS files. Reading assay and PAV tables.',flush=True)
    leads,panel = exposures(xlsx)
    discovery,fg,u,attr = scan(fg_path,leads,meta,False)
    replication,mvp,v,rattr = scan(mvp_path,leads,meta,True)
    cross_check(discovery,replication,fg,mvp)
    eligible = [g for g,r in discovery.items() if r['steiger_pass']]
    eligible_mvp = [g for g,r in replication.items() if r['steiger_pass']]
    paired = [g for g in eligible if discovery[g]['mvp_same_instruments'] and replication[g]['steiger_pass']]
    require(len(eligible)>=SPEC['min_tested_genes'] and len(paired)>=SPEC['min_replication_genes'],
            'Insufficient direction-passing assays')
    print('Assays',len(discovery),len(replication),'paired after direction filter',len(paired),flush=True)
    priority = eligible[:30]
    robustness = sensitivity(discovery,replication,fg,mvp,priority)
    selected = sorted(g for g in set(priority+CLINICAL) if g in eligible and '_' not in g)
    symbols = sorted({symbol for g in priority+CLINICAL for symbol in g.split('_')})
    version,disease,drugs = disease_targets(cache)
    targets = target_lookup(cache,disease,symbols,version)
    require(set(symbols)==set(targets),'Unmapped target symbols')
    reviews = prior_reviews(cache,symbols)
    coloc_res,missing,n_disjoint = colocalize(cache,targets,tissues,fg,fg_path,selected,output)
    classified,clinical,evidence = audit(cache,priority,targets,drugs,discovery,replication,
                                        coloc_res,leads,panel,u,v,reviews)
    hits = [g for g in eligible if discovery[g]['eligible_hit']]
    summary = dict(st10_cis_rows=len(leads),st10_cis_assays=len({x['gene'] for x in leads}),
        st10_distinct_variants=len({x['variant_hg37'] for x in leads}),
        st10_pav_rows=sum(x['pav_flag'] for x in leads),
        st10_direct_pav_rows=sum(x['pav_direct'] for x in leads),
        st15_cis_assays=len({x['gene'] for x in leads if x['st15_cis_assay']}),
        st15_matching_protein_ids=len({x['protein_id'] for x in leads if x['st15_same_protein_id']}),
        finngen_screened=len(discovery),finngen_direction_pass=len(eligible),finngen_lead_qc=attr,
        finngen_instrument_counts=dict(sorted(collections.Counter(x['n_snps'] for x in discovery.values()).items())),
        finngen_mhc=sum(r['in_mhc'] for r in discovery.values()),
        finngen_pav=sum(r['pav_flag'] for r in discovery.values()),
        finngen_hits=hits,non_mhc_hits=[g for g in hits if not discovery[g]['in_mhc']],
        mvp_screened=len(replication),mvp_direction_pass=len(eligible_mvp),mvp_lead_qc=rattr,
        mvp_instrument_counts=dict(sorted(collections.Counter(x['n_snps'] for x in replication.values()).items())),
        mvp_mhc=sum(r['in_mhc'] for r in replication.values()),
        mvp_pav=sum(r['pav_flag'] for r in replication.values()),
        mvp_direction_excluded=[g for g,r in replication.items() if not r['steiger_pass']],
        hits_testable_in_mvp=[g for g in hits if g in paired],
        same_instruments_passing_both=len(paired),replicated_hits=[g for g in hits if discovery[g]['replicated']],
        nominally_concordant_hits=[g for g in hits if discovery[g]['mvp_nominal_concordant']],
        coloc_genes_attempted=len(selected),coloc_gene_tissue_pairs=len(coloc_res),
        coloc_shared_rows=sum(x['n_snps_coloc'] for x in coloc_res),
        coloc_pairs_without_lead=sum(not x['lead_present'] for x in coloc_res),
        coloc_both_tissues=sum(n==2 for n in collections.Counter(r['gene'] for r in coloc_res).values()),
        coloc_disjoint_paired_windows=n_disjoint,pp4_ge_0_8=sum(x['PP_H4']>=.8 for x in coloc_res),
        clinical_assessments={x['gene']:x['assessment'] for x in clinical},
        unreported_druggable_hits=[a['gene'] for a in classified if a['novelty_status']=='unreported_druggable'
                                   and a['gene'] in hits],
        unreported_druggable=[a['gene'] for a in classified if a['novelty_status']=='unreported_druggable'])
    results = dict(status='completed',id=SPEC['id'],summary=summary,methods=METHODS,
        sensitivity_analyses=robustness,
        opentargets_disease_id=DISEASE,opentargets_release=version,prior_art_searches=reviews,
        gene_results=list(discovery.values()),untested_genes=u,
        replication_results=list(replication.values()),replication_untested_genes=v,
        coloc_results=coloc_res,coloc_unavailable=missing,druggability_audit=classified,
        pursued_clinical_targets_audit=clinical,target_evidence=evidence,
        limitations_and_validation_note=LIMITS)
    tsv_write(output/'cis_screen.tsv',leads)
    tsv_write(output/'harmonized_instruments.tsv',[x for g in discovery for x in fg[g]])
    tsv_write(output/'replication_instruments.tsv',[x for g in replication for x in mvp[g]])
    tsv_write(output/'paired_steiger_pass.tsv',[dict(gene=g,finngen_beta=discovery[g]['beta_ivw'],
        finngen_p=discovery[g]['p_ivw_re'],finngen_q=discovery[g]['fdr_q'],
        mvp_beta=replication[g]['beta_ivw'],mvp_p=replication[g]['p_ivw_re'],
        same_sign=discovery[g]['mvp_direction_concordant'],in_mhc=discovery[g]['in_mhc'],
        pav_flag=discovery[g]['pav_flag'],replicated=discovery[g]['replicated']) for g in paired])
    manifest = dict(files=[cache.files[name] for name in sorted(cache.files)],
                    spec_sha256=hashlib.sha256((ROOT/'ProblemSpec.json').read_bytes()).hexdigest())
    json_write(output/'data_manifest.json',manifest)
    json_write(output/'results.json',results)
    print(json.dumps(summary,indent=2))


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--offline-cache',type=Path,help='Require all inputs in this read-only directory')
    parser.add_argument('--out-dir',type=Path,default=ROOT/'attempt')
    args = parser.parse_args()
    run(Cache(args.offline_cache),args.out_dir)
