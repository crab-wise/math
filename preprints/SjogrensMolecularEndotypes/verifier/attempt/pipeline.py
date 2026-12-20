#!/usr/bin/env python3
"""Fit a single-sample pathway classifier in blood and replay a locked signature."""
import argparse
import csv
import gzip
import hashlib
import json
import math
import os
from pathlib import Path
import re
import time

for var in ("MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[var] = "1"

import numpy as np
import pandas as pd
import requests
from scipy.stats import kruskal, rankdata, false_discovery_control
from sklearn.cluster import KMeans
from sklearn.metrics import silhouette_score

PANELS = {
    "ifn1_score": "IFI27 IFI44 IFI44L IFIT1 IFIT2 IFIT3 ISG15 MX1 OAS1 OAS2 RSAD2 USP18",
    "bcell_score": "CD19 CD79A CD79B MS4A1 BANK1 CD40 BTK TNFSF13B MZB1 JCHAIN BLK TNFRSF17",
    "tcell_score": "CD3D CD3E CD3G CD247 CD2 CD8A IL7R LCK IFNG CXCL9 GBP1 CD40LG",
    "myeloid_score": "LYZ FCGR3A FCGR1A CD14 S100A8 S100A9 LST1 JAK1 JAK2 STAT3 SOCS3 CSF3R",
}
AXES = list(PANELS)
# Stable identifiers in order of increasing discovery IFN-I center.
NAMES = ["E1_IFNlow_myeloid", "E2_IFNlow_T", "E3_IFNhigh_Blow",
         "E4_IFNhigh_B_myeloid", "E5_IFNhigh_B_T"]
PRIMARY = {"GSE66795": "fatigue_ordinal", "GSE84844": "ESSDAI", "GSE173808": "IHC_CD45_percent"}


def save(path, obj):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(obj, indent=2, ensure_ascii=False, allow_nan=False) + "\n")
    tmp.replace(path)


def sha(path):
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


class Cache:
    def __init__(self, root, spec):
        self.root = root.absolute()
        self.root.mkdir(exist_ok=True, parents=True)
        self.spec = spec
        self.files = []

    def fetch(self, cohort, url, name=None, body=None):
        path = self.root / (name or url.split("/")[-1])
        tmp = path.with_suffix(".part")
        if not path.is_file():
            for trial in range(4):
                try:
                    method = "GET" if body is None else "POST"
                    with requests.request(method, url, json=body, stream=True, timeout=(15, 120)) as r:
                        r.raise_for_status()
                        with tmp.open("wb") as out:
                            for chunk in r.iter_content(1024 * 1024):
                                out.write(chunk)
                    if path.suffix == ".gz":
                        with gzip.open(tmp) as stream:
                            while stream.read(1024 * 1024):
                                pass
                    elif path.suffix == ".json":
                        reply = json.loads(tmp.read_bytes())
                        if reply.get("errors") or not reply.get("data"):
                            raise ValueError(str(reply)[:600])
                    tmp.replace(path)
                    break
                except (OSError, ValueError, EOFError):
                    tmp.unlink(missing_ok=True)
                    if trial == 3:
                        raise
                    time.sleep(2**trial)
        local = path.relative_to(Path.cwd()) if path.is_relative_to(Path.cwd()) else path
        entry = dict(cohort=cohort, local_path=str(local), source_url=url, sha256=sha(path))
        if body is not None:
            entry.update(method="POST", json_body=body)
        self.files.append(entry)
        return path

    def geo(self, key):
        return self.fetch(key.split("_")[0], self.spec["cohort_urls"][key])

    def annotation(self, cohort, gpl):
        url = f"https://ftp.ncbi.nlm.nih.gov/geo/platforms/{gpl[:-3]}nnn/{gpl}/annot/{gpl}.annot.gz"
        return self.fetch(cohort, url)


def matrix(path, expression=True):
    meta = {}
    with gzip.open(path, "rt", encoding="utf-8") as f:
        for row in csv.reader(f, delimiter="\t"):
            if not row:
                continue
            if row[0] == "!series_matrix_table_begin":
                break
            if row[0].startswith("!Sample_"):
                meta.setdefault(row[0][8:], []).append(row[1:])
        gsms = meta["geo_accession"][0]
        if len(set(gsms)) != len(gsms):
            raise ValueError("Duplicate GSM")
        x = None
        if expression:
            x = pd.read_csv(f, sep="\t", index_col=0, comment="!")
            if list(x.columns) != gsms:
                raise ValueError("Expression column order differs from GEO metadata")
    return meta, x


def annotated(probes, path):
    symbols = {}
    with gzip.open(path, "rt", encoding="utf-8") as f:
        for line in f:
            parts = line.rstrip("\n").split("\t", 3)
            if len(parts) == 4 and re.fullmatch(r"[A-Za-z0-9.-]+", parts[2]):
                symbols[parts[0]] = parts[2]
    return probes.groupby(probes.index.map(symbols)).median().T


def discovery_files(cache):
    return (cache.geo("GSE140161_matrix"), cache.geo("GSE140161_proc"),
            cache.geo("GSE51092"), cache.annotation("GSE51092", "GPL6884"))


def discovery_data(paths, *, cases_only=True):
    ma, _ = matrix(paths[0], False)
    cels = [re.search(r"_(\d{3}-\d\d)(?:_|\.)", name)[1]
            for name in ma["supplementary_file"][0]]
    a = pd.read_csv(paths[1], sep="\t", index_col=0, keep_default_na=False)
    if not (len(set(cels)) == 351 and cels == list(a.columns) and a.index.is_unique):
        raise ValueError("Ambiguous ASSESS CEL-to-processed mapping")
    a.columns = ma["geo_accession"][0]
    mb, probes = matrix(paths[2])
    b = annotated(probes, paths[3])
    case = np.array([s != "disease state: none" for s in mb["characteristics_ch1"][0]])
    if len(b) != 222 or case.sum() != 190:
        raise ValueError("Unexpected GSE51092 case definition")
    shared = sorted(set(a.index) & set(b.columns))
    selected = b.loc[case] if cases_only else b
    x = pd.concat([a.loc[shared].T, selected.loc[:, shared]]).astype(float)
    if not np.isfinite(x.values).all():
        raise ValueError("Incomplete discovery expression")
    return x, ma, np.ones(len(x), dtype=bool) if cases_only else np.r_[np.ones(len(cels), dtype=bool), case]


def choose_genes(x):
    # Match both platform means, penalizing variability. Outcomes never enter.
    ranks = rankdata(x.values, axis=1) / (len(x.columns) + 1)
    by_study = [ranks[:351], ranks[351:]]
    mean = np.stack([s.mean(0) for s in by_study])
    sd = np.stack([s.std(0) for s in by_study])
    markers = set(" ".join(PANELS.values()).split())
    avoid = [s in markers or not re.fullmatch("[A-Z][A-Z0-9-]+", s) for s in x.columns]
    genes = []
    for axis, panel in PANELS.items():
        for marker in panel.split():
            i = x.columns.get_loc(marker)
            cost = ((mean - mean[:, i, None])**2 + 0.25 * sd**2).sum(0)
            cost[avoid] = np.inf
            ref = x.columns[np.argsort(cost, kind="stable")[:16]]
            genes.append(dict(symbol=marker, axis=axis, weight=1/len(panel.split()),
                              references=ref.tolist()))
    return genes


def raw_axes(x, genes):
    if not x.columns.is_unique:
        raise ValueError("Ambiguous gene symbols")
    refs = np.array([g["references"] for g in genes])
    ref = x.reindex(columns=refs.ravel()).to_numpy(float).reshape(len(x), *refs.shape)
    marker = x.reindex(columns=[g["symbol"] for g in genes]).to_numpy(float)[:, :, None]
    valid = np.isfinite(marker) & np.isfinite(ref)
    counts = valid.sum(2)
    wins = (((marker > ref) + 0.5 * (marker == ref)) * valid).sum(2)
    scores = wins / np.maximum(1, counts)
    weights = np.array([[g["weight"] if g["axis"] == a else 0 for a in AXES] for g in genes])
    coverage = (counts > 0) @ (weights > 0).astype(int)
    if np.any(coverage == 0):
        raise ValueError("No measurable marker/reference pairs for an axis")
    return (scores @ weights) / ((counts > 0) @ weights), coverage, counts


def classify(x, model):
    raw, coverage, counts = raw_axes(x, model["genes"])
    z = (raw - model["mean"]) / model["sd"]
    centers = model["endotype_centroids"]
    c = np.array([[center[a] for a in AXES] for center in centers.values()])
    d2 = ((z[:, None, :] - c)**2).sum(2)
    labels = np.array(list(centers))[d2.argmin(1)]
    return z, labels, coverage, counts, np.sqrt(d2.min(1))


def pathway(v):
    return dict(zip(AXES, map(float, v)))


def discover(paths, spec):
    x, meta, _ = discovery_data(paths)
    genes = choose_genes(x)
    raw, _, _ = raw_axes(x, genes)
    mu, sd = raw.mean(0), raw.std(0)
    z = (raw - mu) / sd
    km = KMeans(n_clusters=len(NAMES), n_init=30, random_state=spec["permutation_seed"]).fit(z)
    centers = km.cluster_centers_[np.argsort(km.cluster_centers_[:, 0])]
    model = dict(
        discovery_sha256={p.name: sha(p) for p in paths},
        discovery_cases={"GSE140161": 351, "GSE51092": 190}, excluded_controls={"GSE51092": 32},
        axes=AXES, genes=genes, mean=mu.tolist(), sd=sd.tolist(),
        scoring=("Within each sample take each marker's fraction of measured discovery references "
                 "below it, giving half credit for ties. Use weighted means over available markers "
                 "per axis, then subtract the fitted mean and divide by population SD. "
                 "Choose the nearest Euclidean center, breaking ties in listed order."),
        training=("Median over unambiguous probes per symbol. For each marker choose the 16 "
                  "non-panel genes minimizing summed squared differences of mean within-sample "
                  "percentile across two discovery platforms plus 0.25 times summed variance. "
                  "K-means with 30 initializations. Five groups distinguish B-high and B-low "
                  "states within high IFN and retain myeloid versus T-cell contrasts."),
        seed=spec["permutation_seed"], endotype_centroids=dict(zip(NAMES, map(pathway, centers))),
        primary_traits=PRIMARY, clinical_population="Cases with observed outcomes only",
        discovery_silhouette=float(silhouette_score(z, km.labels_)),
        discovery_axis_rank=int(np.linalg.matrix_rank(z)),
        shared_discovery_symbols=len(x.columns))
    _, labels, _, _, dist = classify(x, model)
    model["discovery_distance_p95"] = float(np.quantile(dist, 0.95))
    status = {row[0].split(":")[0]: np.array([v.split(": ")[1] == "Positive" for v in row])
              for row in meta["characteristics_ch1"] if row[0].startswith("antiss")}
    model["discovery_profiles"] = {
        name: dict(GSE140161=int(sum(labels[:351] == name)), GSE51092=int(sum(labels[351:] == name)),
                   ASSESS_positive_counts={k: int(sum(v[labels[:351] == name])) for k, v in status.items()})
        for name in NAMES}
    if len(genes) < spec["min_signature_genes"] or len(centers) < spec["min_endotypes"]:
        raise ValueError("Signature below required size")
    return model


# Held-out expression and phenotype validation

def characteristics(meta):
    fields = {}
    for row in meta["characteristics_ch1"]:
        parts = [s.split(": ", 1) for s in row]
        key = parts[0][0]
        if key in fields or any(k != key for k, v in parts):
            raise ValueError(f"Inconsistent clinical field {key}")
        fields[key] = [v for k, v in parts]
    return pd.DataFrame(fields, index=meta["geo_accession"][0]).replace("NA", np.nan)


def gland_data(path, meta):
    # The count matrix has both short and long identifiers and a trailing empty field.
    with gzip.open(path, "rt") as stream:
        rows = csv.reader(stream)
        short, long = next(rows)[3:-1], next(rows)[3:-1]
    names = meta["description"][0]
    if (len(short) != len(set(short)) or set(short) != set(names) or
            [dict(zip(short, long))[k] for k in names] != meta["title"][0]):
        raise ValueError("GEO sample identifiers do not match the RNA-seq count columns")
    table = pd.read_csv(path, skiprows=[1], usecols=["Symbol", *names], low_memory=False)
    x = table.groupby("Symbol")[names].median().T
    x.index = meta["geo_accession"][0]
    return x


def read_heldout(cache, cohort):
    if cohort == "GSE173808":
        meta, _ = matrix(cache.geo(cohort + "_matrix"), False)
        x = gland_data(cache.geo(cohort + "_counts"), meta)
    else:
        meta, probes = matrix(cache.geo(cohort))
        gpl, = set(meta["platform_id"][0])
        x = annotated(probes, cache.annotation(cohort, gpl))
    f = characteristics(meta)
    if not f.index.equals(x.index) or len(x) != {"GSE66795": 160, "GSE84844": 60, "GSE173808": 114}[cohort]:
        raise ValueError("Unexpected sample alignment or size")
    d = pd.DataFrame({"tissue": f["tissue"], "donor": x.index}, index=x.index)
    y = pd.DataFrame(index=x.index)
    if cohort == "GSE66795":
        d["case"] = f["patient group"] == "Patient"
        y["fatigue_ordinal"] = f["fatigue status"].map({"Low": 1, "Mid": 2, "High": 3})
        if not y.fatigue_ordinal.notna().equals(d["case"]):
            raise ValueError("Unclassified fatigue status")
    elif cohort == "GSE84844":
        d["case"] = f["disease"] == "primary Sjogren's syndrome"
        y["ESSDAI"] = f["essdai"].astype(float)
        y["anti_SSA_GEO"] = f["ro_ssa"].astype(float)
        y["IgG_GEO"] = f["igg"].astype(float)
    else:
        d["donor"] = f["sjnumber"]
        d["case"] = f["acr eular"] == "positive"
        if d.duplicated(["donor", "tissue"]).any() or f.groupby("sjnumber")["acr eular"].nunique().max() != 1:
            raise ValueError("Invalid donor pairing")
        for suffix, key in [("%cd45", "IHC_CD45_percent"), ("focus score", "focus_score"),
                            ("infiltration phenotype", "histology")]:
            own_site = [f.at[i, tissue.split()[0] + " " + suffix] for i, tissue in d.tissue.items()]
            if key == "histology":
                d[key] = own_site
            else:
                y[key] = np.array(own_site, float)
        y["SSA_positive"] = f["ssa"].map({"Positive": 1, "Negative": 0})
        y["ESSDAI"] = f["essdai"].astype(float)
    return x, d, y


def blocks_by_site(d):
    # Exchange complete outcome vectors only among donors with identical observed sites.
    groups = {}
    for _, part in d.reset_index(drop=True).groupby("donor", sort=True):
        ordered = part.sort_values("tissue")
        groups.setdefault(tuple(ordered.tissue), []).append(ordered.index.to_list())
    return [np.asarray(v) for _, v in sorted(groups.items())]


def test_trait(labels, y, d, spec):
    keep = d["case"].to_numpy() & np.isfinite(y)
    vals, group = y[keep], labels[keep]
    names, codes, n = np.unique(group, return_inverse=True, return_counts=True)
    info = dict(n_clinical=len(vals), n_donors=int(d.loc[keep, "donor"].nunique()),
                group_sizes=dict(zip(names, n.tolist())))
    if len(n) < 2 or np.ptp(vals) == 0:
        return dict(**info, untestable="Only one occupied group or constant outcome")
    h, p = kruskal(*(vals[codes == j] for j in range(len(n))))
    # H is monotone in sum R_j^2 / n_j. Double midranks, center, and use integer
    # weights so ties count even when floating point group sums would round down.
    r = (2 * rankdata(vals)).astype(np.int64) - (len(vals) + 1)
    lcm = math.lcm(*map(int, n))
    dtype = np.int64 if lcm * int(r @ r) < 2**63 else object
    weights = np.array([lcm // int(k) for k in n], dtype=dtype)
    membership = (codes[:, None] == np.arange(len(n))).astype(np.int64)

    def stat(sums):
        return (sums.astype(dtype)**2) @ weights

    obs = stat(r @ membership)
    np.testing.assert_allclose(h, (len(r)-1) * int(obs) / (lcm * int(r @ r)), atol=1e-10)
    draws = spec["n_permutations"]
    rng = np.random.default_rng(spec["permutation_seed"])
    # GEO order in, successive fixed-size groups in lexical label order out.
    perms = np.stack([rng.permutation(r) for _ in range(draws)])
    ge = int((stat(np.add.reduceat(perms, np.r_[0, n.cumsum()[:-1]], axis=1)) >= obs).sum())
    info.update(kruskal_h=float(h), kruskal_p=float(p), permutation_ge=ge, permutation_p=(1+ge)/(1+draws))
    if "histology" in d:
        blocks = blocks_by_site(d.loc[keep])
        rng = np.random.default_rng(spec["permutation_seed"])
        for row in perms:
            for block in blocks:
                row[block] = r[rng.permutation(block, axis=0)]
        ge = int((stat(perms @ membership) >= obs).sum())
        info.update(donor_block_ge=ge, donor_block_permutation_p=(1+ge)/(1+draws),
                    donors_by_observed_site_pattern=[dict(n=len(b), sites=d.loc[keep].iloc[b[0]].tissue.tolist())
                                                     for b in blocks])
    return info


def summary(values):
    vals = values.dropna().to_numpy()
    if not len(vals):
        return {"n": 0}
    return dict(n=len(vals), mean=float(vals.mean()), median=float(np.median(vals)),
                quartiles=np.quantile(vals, [0.25, 0.75]).tolist())


def evaluate(cohort, x, d, y, model, spec):
    axes = model["axes"]
    z, labels, coverage, counts, distances = classify(x, model)
    # A row scored alone must get the same coordinates and assignment.
    for i in range(len(x)):
        one = classify(x.iloc[[i]], model)
        np.testing.assert_allclose(z[i], one[0][0], rtol=0, atol=1e-13)
        if labels[i] != one[1][0]:
            raise ValueError("Batch-dependent assignment")
    primary = model["primary_traits"][cohort]
    output = pd.DataFrame({"cohort": cohort, "sample_id": x.index, "assigned_endotype": labels}, index=x.index)
    output[axes] = z
    output["clinical_trait"] = primary
    output["clinical_value"] = y[primary].where(d["case"])
    details = pd.concat([output.iloc[:, :3], d, y], axis=1)
    details["nearest_distance"] = distances
    for j, axis in enumerate(axes):
        details[axis + "_markers"] = coverage[:, j]
    results = {k: test_trait(labels, y[k].to_numpy(), d, spec) for k in y}
    profiles = {}
    for name in model["endotype_centroids"]:
        hit = labels == name
        cases = hit & d["case"].values
        profiles[name] = dict(n=int(hit.sum()), n_cases=int(cases.sum()),
                              pathway_means=output.loc[hit, axes].mean().to_dict() if hit.any() else None,
                              case_pathway_means=output.loc[cases, axes].mean().to_dict() if cases.any() else None,
                              case_traits={k: summary(y.loc[cases, k]) for k in y})
    info = dict(cohort=cohort, n_samples=len(x), n_cases=int(d["case"].sum()),
                silhouette_score=float(silhouette_score(z, labels)),
                clinical_trait=primary, **results.pop(primary), secondary_traits=results,
                endotype_profiles=profiles,
                missing_markers=[g["symbol"] for g, c in zip(model["genes"], counts.max(0)) if not c],
                min_measured_markers=dict(zip(axes, coverage.min(0).tolist())),
                median_measured_pairs=int(np.median(counts.sum(1))),
                n_above_discovery_distance_p95=int(sum(distances > model["discovery_distance_p95"])))
    if "histology" in d:
        paired = details.pivot(index="donor", columns="tissue", values="assigned_endotype").dropna()
        info.update(total_donors=d.donor.nunique(), paired_donors=len(paired),
                    paired_same_assignment=int((paired.nunique(axis=1) == 1).sum()),
                    histology_counts=d.histology.value_counts(dropna=False).to_dict(),
                    clinical_tests_per_gland={})
        typical = d.histology.isin(["Group I", "Group II", "Group III", "Group IV"]).to_numpy()
        info["sensitivity_groups_I_to_IV"] = test_trait(
            labels[typical], y.loc[typical, primary].to_numpy(), d.loc[typical], spec)
        for site, sub in d.groupby("tissue"):
            loc = d.tissue.to_numpy() == site
            info["clinical_tests_per_gland"][site] = {
                k: test_trait(labels[loc], y.loc[loc, k].to_numpy(), sub.drop(columns="histology"), spec) for k in y}
    return output, details, info


def adjust_primary(rows):
    # Family of three prespecified endpoints. Use donor exchangeability where applicable.
    p = [r.get("donor_block_permutation_p", r["permutation_p"]) for r in rows]
    for row, q in zip(rows, false_discovery_control(p, method="bh")):
        row["primary_bh_q"] = float(q)


# Open Targets disease and trial evidence

URL = "https://api.platform.opentargets.org/graphql"
QUERY = """
query SjogrenCandidates($disease: String!) {
  disease(efoId: $disease) {
    id name
    drugAndClinicalCandidates(page: {index: 0, size: 1000}) {
      count
      rows {
        maxClinicalStage
        clinicalReports { id source url clinicalStage trialOverallStatus }
        drug {
          id name
          mechanismsOfAction {
            rows { mechanismOfAction actionType targetName curation targets { id approvedSymbol } }
          }
        }
      }
    }
  }
}
"""


def candidates(cache):
    disease = cache.spec["opentargets_disease_id"]
    body = {"query": QUERY, "variables": {"disease": disease}}
    path = cache.fetch("OpenTargets", URL, f"{disease}_candidates.json", body)
    record = json.loads(path.read_bytes())["data"]["disease"]
    page = record["drugAndClinicalCandidates"]
    if record["id"] != disease or len(page["rows"]) != page["count"]:
        raise ValueError("Incomplete or mismatched Open Targets response")
    return {r["drug"]["name"]: r for r in page["rows"]}


ASSOCIATIONS = """query Associations($disease: String!, $genes: [String!]!) {
  disease(efoId: $disease) {
    id name
    associatedTargets(Bs: $genes, page: {index: 0, size: 100}) {
      count rows {target {id approvedSymbol} score}
    }
  }
}"""
PAPER = "https://eutils.ncbi.nlm.nih.gov/entrez/eutils/efetch.fcgi?db=pubmed&id=37932009&retmode=xml"

# Axis concordance is a study-design hypothesis. Neither treatment nor outcome
# data from the held-out cohorts are used to construct these rules.
MAPPING = {
    "ANIFROLUMAB": ("Type I IFN receptor blockade", ["IFNAR1"], ["ifn1_score"]),
    "IANALUMAB": ("BAFF receptor binding", ["TNFRSF13C"], ["bcell_score"]),
    "TELITACICEPT": ("BAFF and APRIL inhibition", ["TNFSF13B", "TNFSF13"], ["bcell_score"]),
    "DAZODALIBEP": ("CD40 ligand blockade", ["CD40LG"], ["bcell_score", "tcell_score"]),
    "REMIBRUTINIB": ("BTK inhibition", ["BTK"], ["bcell_score"]),
    "UPADACITINIB": ("JAK inhibition including JAK1", ["JAK1"], ["myeloid_score"]),
    "FILGOTINIB": ("JAK inhibition including JAK1", ["JAK1"], ["myeloid_score"]),
    "RITUXIMAB": ("CD20 binding", ["MS4A1"], ["bcell_score"]),
    "ABATACEPT": ("CD80 and CD86 inhibition", ["CD80", "CD86"], ["tcell_score"]),
    "TOCILIZUMAB": ("IL-6 receptor blockade", ["IL6R"], ["myeloid_score"]),
}


def mechanisms(candidate):
    return (candidate["drug"]["mechanismsOfAction"] or {"rows": []})["rows"]


def audit(cache, model):
    from xml.etree import ElementTree
    rows = candidates(cache)
    disease = cache.spec["opentargets_disease_id"]
    ids = {t["approvedSymbol"]: t["id"] for r in rows.values()
           for m in mechanisms(r) for t in m["targets"]}
    wanted = {g for _, symbols, _ in MAPPING.values() for g in symbols}
    body = dict(query=ASSOCIATIONS,
                variables=dict(disease=disease, genes=sorted(ids[g] for g in wanted)))
    path = cache.fetch("OpenTargets", URL, f"{disease}_targets.json", body)
    record = json.loads(path.read_bytes())["data"]["disease"]
    assoc = {r["target"]["approvedSymbol"]: r for r in record["associatedTargets"]["rows"]}
    if record["id"] != disease or set(assoc) != wanted:
        raise ValueError("Incomplete disease-target association data")
    paper = ElementTree.parse(cache.fetch("PubMed", PAPER, "PMID37932009.xml"))
    title = paper.findtext(".//ArticleTitle").lower()
    if ("remibrutinib" not in title or "btk inhibitor" not in title or
            "NCT04035668" not in "".join(paper.getroot().itertext())):
        raise ValueError("Missing trial link for remibrutinib")
    items = []
    for name, (drug_class, targets, axes) in MAPPING.items():
        r = rows[name]
        trials = sorted(t["id"].upper() for t in r["clinicalReports"] if t["id"].lower().startswith("nct"))
        inferred = {t["approvedSymbol"] for m in mechanisms(r) for t in m["targets"]}
        source = "Open Targets drug mechanism"
        if name == "REMIBRUTINIB" and "BTK" not in inferred:
            if "NCT04035668" not in trials:
                raise ValueError("Trial missing from Open Targets")
            source = ("https://pubmed.ncbi.nlm.nih.gov/37932009/ links BTK to remibrutinib via NCT04035668. "
                      "Open Targets lists the candidate and disease-target association separately.")
        elif not set(targets).issubset(inferred):
            raise ValueError(f"Mechanism mismatch for {name}")
        matched = {key: {a: center[a] for a in axes}
                   for key, center in model["endotype_centroids"].items()
                   if all(center[a] >= 0.5 for a in axes)}
        items.append(dict(disease_id=disease, drug=name.lower(), drug_id=r["drug"]["id"],
                          drug_class=drug_class, targets=targets, mechanism_source=source,
                          ot_mechanism_targets=sorted(inferred), ot_max_stage=r["maxClinicalStage"],
                          ot_associations=[assoc[t] for t in targets], trial_ids=trials,
                          axes=axes, matched_endotypes=matched,
                          purpose=("contextual comparator" if name in {"RITUXIMAB", "ABATACEPT", "TOCILIZUMAB"}
                                   else "trial stratification hypothesis")))
    return items


def discovery_table(paths, model):
    x, meta, case = discovery_data(paths, cases_only=False)
    z, labels, _, _, distance = classify(x, model)
    cohort = np.where(x.index.isin(meta["geo_accession"][0]), "GSE140161", "GSE51092")
    frame = pd.DataFrame(dict(cohort=cohort, sample_id=x.index, fit_case=case, assigned_endotype=labels))
    frame[AXES] = z
    frame["nearest_distance"] = distance
    for row in meta["characteristics_ch1"]:
        if row[0].startswith("antiss"):
            label = row[0].split(" ")[0]
            frame[label] = pd.Series([v.split(": ")[1] for v in row])
    return frame


def validate(cache, out, model, signature_hash, paths):
    spec = cache.spec
    discovery = discovery_table(paths, model)
    tables, phenotypes, rows = [], [], []
    for cohort in spec["heldout_cohorts"]:
        x, d, y = read_heldout(cache, cohort)
        table, details, row = evaluate(cohort, x, d, y, model, spec)
        tables.append(table)
        phenotypes.append(details)
        rows.append(row)
    adjust_primary(rows)
    held = pd.concat(tables)
    if not pd.concat([discovery.sample_id, held.sample_id]).is_unique:
        raise ValueError("Duplicate GSM across cohorts")
    drugs = audit(cache, model)
    datasets = {"discovery_endotypes.tsv": discovery, "heldout_endotypes.tsv": held,
                "heldout_phenotypes.tsv": pd.concat(phenotypes)}
    for filename, frame in datasets.items():
        frame.to_csv(out / filename, sep="\t", index=False, na_rep="NA")
    save(out / "data_manifest.json", dict(files=cache.files))
    results = dict(
        status="completed", analysis_mode=spec["analysis_mode"], frozen_signature_sha256=signature_hash,
        n_discovery=len(discovery), n_fit_cases=int(discovery.fit_case.sum()), n_heldout=len(held),
        discovery_profiles=model["discovery_profiles"],
        primary_analysis=(
            "All samples receive nearest-center assignments and enter Euclidean silhouette estimates. "
            "Only observed outcomes from cases enter clinical tests. GSE66795 fatigue uses Low=1, "
            "Mid=2, High=3. GSE84844 ro_ssa and igg retain GEO numeric scales. GSE173808 cases are "
            "ACR/EULAR positive, with CD45 and focus scores taken from the sampled gland. "
            "Gene symbols match exactly after within-sample medians over unambiguous probes or "
            "duplicate symbols. RNA-seq uses raw gene counts. No cross-sample recalibration."),
        permutation_seed=spec["permutation_seed"], n_permutations=spec["n_permutations"],
        tests=("Tie-corrected Kruskal-Wallis H with asymptotic chi-square p. Reset default_rng per "
               "trait and shuffle midranks in GEO order into groups of fixed size in label order. "
               "Permutation p = (1 + number at least as extreme)/(1 + draws). Pooled biopsy tests "
               "are descriptive. For inference, shuffle donors with the same set of observed glands "
               "as whole blocks, preserving site order. Primary BH adjustment covers fatigue, blood "
               "ESSDAI and donor-blocked CD45. Secondary and per-site tests are exploratory."),
        heldout_endotype_validation=rows,
        drug_mapping_rule=("Map a candidate when every indicated axis of the discovery centroid is "
                           "at least 0.5 discovery SD above its mean. CD40 ligand requires both B and T. "
                           "Unmatched groups remain unassigned. These are hypotheses for testing "
                           "treatment-by-endotype interactions, with no inferred efficacy or reversal. "
                           "Open Targets stages describe disease-specific records and their scores "
                           "describe gene associations. Neither quantifies therapeutic response."),
        drug_target_audit=drugs,
        limitations_and_validation_note=(
            "These bulk profiles mix cell abundance with transcriptional activity. IFN-low does "
            "not establish symptom dominance. Several groups are small or absent. Array probe "
            "effects, RNA-seq gene length bias and tissue shifts limit transfer, especially for "
            "biopsies beyond the discovery 95th percentile of nearest-center distance. Biopsies "
            "include paired sites, lymph node and unclassified histology. These data cannot establish "
            "causes of failed trials, diagnosis or treatment benefit. Validate with independent "
            "donors, measured cell fractions, perturbation studies and prospective randomized trials."))
    if sha(out / "frozen_signature.json") != signature_hash:
        raise ValueError("Signature changed during validation")
    save(out / "results.json", results)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=("discovery-only", "full"), required=True)
    parser.add_argument("--cache-dir", type=Path, required=True)
    parser.add_argument("--out-dir", type=Path, required=True)
    args = parser.parse_args()
    out = args.out_dir
    out.mkdir(exist_ok=True, parents=True)
    spec_path = Path("ProblemSpec.json")
    if not spec_path.is_file():
        spec_path = Path(__file__).resolve().parents[1] / "ProblemSpec.json"
    spec = json.loads(spec_path.read_bytes())
    cache = Cache(args.cache_dir, spec)
    paths = discovery_files(cache)
    lock = out / "frozen_signature.json"
    if args.mode == "discovery-only" or not lock.exists():
        save(lock, discover(paths, spec))
    if args.mode == "discovery-only":
        return
    model = json.loads(lock.read_bytes())
    if model["discovery_sha256"] != {p.name: sha(p) for p in paths}:
        raise ValueError("Discovery inputs changed since freeze")
    validate(cache, out, model, sha(lock), paths)


if __name__ == "__main__":
    main()
