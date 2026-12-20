"""Rebuild the Sjögren's screen figures from the frozen MR and locus tables."""
from collections import defaultdict
import csv
import hashlib
from itertools import groupby
import json
from math import erfc, log10, isclose, sqrt
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap
from matplotlib.lines import Line2D
from matplotlib.patches import Rectangle
import numpy as np
from scipy.special import logsumexp

OUT = Path(__file__).resolve().parent
ROOT = OUT.parent
INDEX = json.loads((ROOT / "manifest.json").read_text())
WORK = ROOT.parent.parent / "work" / ROOT.name
SPEC_FILE = WORK / INDEX["spec_filename"]
SPEC = json.loads(SPEC_FILE.read_text())
RESULT = WORK / INDEX["candidate_filename"]
DATA = json.loads(RESULT.read_text())
VERIFY = json.loads((ROOT / "verify_result.json").read_text())
assert VERIFY["solved"] and hashlib.sha256(SPEC_FILE.read_bytes()).hexdigest() == VERIFY["actual_spec_sha256"]
assert SPEC["id"] == DATA["id"] == "sj-gen-ukbppp-proteome-wide-mr-coloc"
assert SPEC["opentargets_disease_id"] == DATA["opentargets_disease_id"]
SUMMARY = DATA["summary"]
AUDIT = DATA["target_evidence"]
ALPHA, SHARING = 0.05, 0.80

INK, MUTED, RULE = "#142F43", "#445D6D", "#B1C2CB"
TEAL, RUST, PLUM = "#007C71", "#C2521B", "#783669"
plt.rcParams.update({
    "font.family": "DejaVu Sans", "font.size": 9.5, "axes.labelsize": 10,
    "axes.spines.top": False, "axes.spines.right": False,
    "axes.edgecolor": RULE, "axes.linewidth": 0.8, "axes.labelcolor": INK,
    "xtick.color": MUTED, "ytick.color": MUTED, "text.color": INK,
    "pdf.fonttype": 42, "figure.facecolor": "white", "axes.facecolor": "white",
    "savefig.facecolor": "white", "mathtext.default": "regular",
})


def rows(filename):
    with (RESULT.parent / filename).open(newline="") as handle:
        yield from csv.DictReader(handle, delimiter="\t")


def screen(filename, key):
    """Recalculate slopes, multiplicative random-effects SE, direction and BH."""
    groups = defaultdict(list)
    for row in rows(filename):
        assert float(row["F"]) >= SPEC["min_f_stat"]
        groups[row["gene"]].append(row)
    verified = {r["gene"]: r for r in DATA[key]}
    assert groups.keys() == verified.keys()
    est = {}
    for gene, entries in groups.items():
        def col(k):
            return np.array([float(r[k]) for r in entries])

        def r2(trait):
            z2 = (col("beta_" + trait) / col("se_" + trait))**2
            return np.clip(np.sum(z2 / (z2 + col("n_" + trait) - 2)), 1e-15, .999999)

        x, y, s = col("beta_exp"), col("beta_out"), col("se_out")
        if len(x) == 1:
            b, se = y[0]/x[0], s[0]/abs(x[0])
        else:
            w = s**-2 * x*x
            b = np.average(y/x, weights=w)
            q = np.sum(((y-b*x)/s)**2)
            se = sqrt(max(1., q/(len(x)-1)) / w.sum())
        p = max(1e-300, erfc(abs(b/se)/sqrt(2)))
        mhc = any(r["chr"] == "6" and 25000000 <= int(r["pos_grch38"]) <= 34000000 for r in entries)
        pav = any(r["pav_flag"] == "True" for r in entries)
        passed = bool(r2("exp") > r2("out"))
        v = verified[gene]
        assert (mhc, pav, passed) == (v["in_mhc"], v["pav_flag"], v["steiger_pass"])
        assert isclose(b, v["beta_ivw"]) and isclose(p, v["p_ivw_re"])
        est[gene] = dict(b=b, p=p, mhc=mhc, pav=pav, passed=passed,
                         variants={r["variant_hg37"] for r in entries})
    order = sorted(est, key=lambda g: (est[g]["p"], g))
    adj = 1.
    for rank, gene in reversed(list(enumerate(order, 1))):
        e = est[gene]
        adj = min(adj, e["p"] * len(est) / rank)
        e.update(q=adj, hit=adj < ALPHA and e["passed"])
        assert isclose(adj, verified[gene]["fdr_q"]) and e["hit"] == verified[gene]["eligible_hit"]
    return {g: est[g] for g in order}


def posteriors():
    """Wakefield ABFs for GTEx expression and FinnGen, with distinct-SNP H3."""
    expected = {(d["gene"], d["tissue"]): d for d in DATA["coloc_results"]}
    pp = {}
    loci = rows("coloc_loci.tsv")
    for key, block in groupby(loci, lambda r: (r["gene"], r["tissue"])):
        cols = ("beta_exp", "se_exp", "beta_out", "se_out")
        a = np.array([[float(row[k]) for k in cols] for row in block])
        assert key not in pp and len(a) == expected[key]["n_snps_coloc"] >= SPEC["min_coloc_snps"]

        def log_abf(b, se, w):
            return .5*((b/se)**2 * w/(w+se**2) - np.log1p(w/se**2))

        x = log_abf(*a[:, :2].T, SPEC["coloc_w1"])
        y = log_abf(*a[:, 2:].T, SPEC["coloc_w2"])
        left = np.r_[-np.inf, np.logaddexp.accumulate(y[:-1])]
        right = np.r_[np.logaddexp.accumulate(y[:0:-1])[::-1], -np.inf]
        evidence = [0, logsumexp(x), logsumexp(y),
                    logsumexp(x + np.logaddexp(left, right)), logsumexp(x+y)]
        lw = np.log([1., 1e-4, 1e-4, 1e-8, 1e-5]) + evidence
        prob = np.exp(lw - logsumexp(lw))
        assert np.isclose(prob.sum(), 1.)
        np.testing.assert_allclose(prob, [expected[key][f"PP_H{i}"] for i in range(5)], rtol=1e-9)
        pp[key] = prob[4]
    assert pp.keys() == expected.keys() and len(pp) == SUMMARY["coloc_gene_tissue_pairs"]
    assert sum(v >= SHARING for v in pp.values()) == SUMMARY["pp4_ge_0_8"] == 0
    return pp


def render(fig, dest, ext):
    # Omit the run timestamp so the verifier can compare the exact PDF bytes.
    metadata = {"CreationDate": None} if ext == "pdf" else None
    fig.savefig(dest, format=ext, dpi=240, bbox_inches="tight", pad_inches=.08,
                metadata=metadata)


def describe(fig, name, title, caption):
    assert "—" not in caption
    return fig, dict(id=name, pdf=f"figures/{name}.pdf", png=f"figures/{name}.png",
                     title=title, caption=caption)


def heading(fig, x, letter, title, sub):
    fig.text(x, .975, letter, va="top", fontsize=12, weight="bold", color=TEAL)
    fig.text(x+.039, .975, title, va="top", fontsize=11, weight="bold")
    fig.text(x, .902, sub, va="top", color=MUTED)


def label(ax, xy, name, offset, color):
    ax.annotate(name, xy, xytext=offset, textcoords="offset points",
                ha="left" if offset[0] > 0 else "right", va="center",
                color=color, weight="bold" if color == TEAL else "normal",
                bbox=dict(facecolor="white",edgecolor="none",pad=0),
                arrowprops=dict(arrowstyle="-", lw=.75, color=color, shrinkA=2, shrinkB=4),
                zorder=8)


def discovery(fg, mvp, hits, lead):
    fig = plt.figure(figsize=(7.1, 3.65))
    a, b = [fig.add_axes(rect) for rect in ((.088,.236,.398,.575),(.611,.236,.371,.575))]
    n, k = len(fg), len(hits)
    heading(fig, .012, "A", "FinnGen R12 discovery", f"{n:,} plasma targets  ·  {k} hits at 5% FDR")
    heading(fig, .515, "B", "MVP EUR replication", f"{len(SUMMARY['replicated_hits'])} of {k} hits replicated with matched instruments")
    for ax in (a, b):
        ax.tick_params(length=3, pad=3)
        ax.axvline(0, lw=.8, color="#D5DFE6", zorder=0)
        ax.set_xlabel("FinnGen MR effect (log OR)")
    # Compress only the vertical spacing. Tick labels stay in -log10(P) units.
    a.set_yscale("symlog", linthresh=5, linscale=.9)
    a.set_yticks([0,1,2,3,4,5,10,20,50,100], labels=["0","1","2","3","4","5","10","20","50","100"])
    a.set(xlim=(-2.25,4.22), ylim=(-.2,130), xticks=range(-2,5),
          ylabel="−log₁₀ P (log scale above 5)")
    a.grid(axis="y", color="#E4EBEF", lw=.55, zorder=0)
    a.set_axisbelow(True)
    cutoff = -log10(ALPHA*k/n)
    assert {g for g,r in fg.items() if -log10(r["p"]) > cutoff} == set(hits)
    a.axhline(cutoff, color=MUTED, lw=1, ls=(0,(3,2)))
    a.annotate("5% FDR", (4.15,cutoff), xytext=(0,3), textcoords="offset points",
               ha="right", color=MUTED)
    b.set(xlim=(-1.38,2.15), ylim=(-.32,.46), xticks=[-1,0,1],
          yticks=np.arange(-.3,.41,.1), ylabel="MVP MR effect (log OR)")
    b.axhline(0, lw=.85, color="#D5DFE6", zorder=0)
    # The two flags can overlap. Keep a separate symbol for the intersection.
    styles = [("Other unflagged","#7995A8","o"), ("PAV only","#A288B7","o"),
              ("MHC only",RUST,"^"), ("MHC + PAV",PLUM,"D"), (lead+" (tractable)",TEAL,"o")]
    def category(g):
        return 4 if g == lead else 2*fg[g]["mhc"] + fg[g]["pav"]
    def point(g):
        return fg[g]["b"], -log10(fg[g]["p"])
    for i, (_, col, marker) in enumerate(styles):
        genes = [g for g in fg if category(g) == i and g not in hits]
        if genes:
            a.scatter(*zip(*(point(g) for g in genes)), color=col, marker=marker,
                      s=10 if i<2 else 18, alpha=.48 if i<2 else .78, lw=0, zorder=2)
    # Offsets are typography in points. Every anchor is the unmodified estimate.
    offsets = {"HLA-E":(-12,5), "BTN2A1":(10,5), "LTB":(12,-5),
               "HCG22":(-12,0), "BTN3A2":(13,-6), "CFB":(-14,5), lead:(-11,0)}
    right = {"HLA-E":(-12,5), "BTN2A1":(7,15), "LTB":(10,-5),
             "HCG22":(-9,13), "BTN3A2":(21,-18), "CFB":(-10,-8),
             "MICB_MICA":(9,-10), lead:(26,13), "BTN1A1":(-9,-13)}
    for g in hits:
        _, col, sym = styles[category(g)]
        xy = fg[g]["b"], mvp[g]["b"]
        for ax, pt in ((a,point(g)),(b,xy)):
            ax.scatter(*pt, s=40 if g!=lead else 52, color=col, marker=sym,
                       lw=.8, edgecolor="white", zorder=7 if g==lead else 6)
        if g in offsets:
            label(a, point(g), g, offsets[g], col)
        label(b, xy, g, right[g], col)
    keys = [Line2D([],[], marker=sym, color=col, ls="", ms=6, label=txt)
            for txt,col,sym in styles]
    fig.legend(handles=keys, loc="lower center", bbox_to_anchor=(.51,-.003),
               frameon=False, ncol=len(keys), handlelength=1, columnspacing=1.3, handletextpad=.35)
    return describe(fig, "fig1", "Plasma cis-pQTL MR for Sjögren’s disease in FinnGen and MVP",
        f"At 5% FDR, FinnGen identified {sum(fg[g]['mhc'] for g in hits)} MHC hits and one non-MHC hit, {lead} (q = {fg[lead]['q']:.5f}), among {n:,} plasma targets. "
        f"No hit replicated in MVP at P < 0.05/{k} with the same effect direction, and {lead} reversed sign (P = {mvp[lead]['p']:.3f}).")


def evidence(fg, hits, lead, pp):
    clinical = [g for g in SPEC["pursued_clinical_targets"] if g in fg]
    assert len(clinical) == len(hits) and not set(clinical).intersection(hits)
    assert all(AUDIT[g]["pursued"] and not fg[g]["hit"] for g in clinical)
    tissues = ["minor_salivary_gland", "blood"]
    grades = {"PHASE_2": "2", "PHASE_2_3": "2/3", "PHASE_3": "3"}
    stages = {"–":"#F1F4F6", "2":"#FCE1C1", "2/3":"#F7BD85", "3":"#AC481D"}
    cmap = LinearSegmentedColormap.from_list("sharing", ["#EDF6F5","#8BD4C7","#005952"])
    shown = [pp[g,t] for g in hits+clinical for t in tissues if (g,t) in pp]
    vmax = max(shown)
    fig = plt.figure(figsize=(7.12,3.65))
    for start, tag, name, sub, genes in [
        (.005, "A", "FinnGen discoveries", "Targets ranked by MR P value", hits),
        (.521, "B", "Clinical targets", "Pursued targets tested in FinnGen", clinical)]:
        heading(fig, start, tag, name, sub)
        ax = fig.add_axes([start,.177,.475,.615])
        ax.set(xlim=(0,1), ylim=(len(genes),0))
        ax.set_axis_off()
        bounds = [0,.302,.469,.661,.843,1]
        centers = (np.array(bounds[:-1])+bounds[1:])/2
        for i, title in enumerate(["Target","MR q","Gland","Blood","Phase"]):
            ax.text(centers[i] if i else 0, -.19, title, va="bottom",
                    ha="center" if i else "left", weight="bold")
        for j,g in enumerate(genes):
            d = AUDIT[g]
            phase = max((drug["stage"] for drug in d["disease_drug_candidates"]),
                        key=list(grades).index, default=None)
            stage = grades.get(phase, "–")
            q = fg[g]["q"]
            vals = [pp.get((g,t)) for t in tissues]
            assert all(
                v is None and t not in d["coloc_pp_h4"] or
                v is not None and isclose(v,d["coloc_pp_h4"][t]) for t,v in zip(tissues,vals))
            def fmt(v):
                return "NA" if v is None else "<0.001" if v < .001 else f"{v:.3f}"
            for i,txt in enumerate([g,fmt(q),*map(fmt,vals),stage]):
                face, text = "white", INK
                if i in (2,3):
                    p = vals[i-2]
                    if p is None:
                        face,text = "#F1F4F6",MUTED
                    else:
                        face = cmap(float(p/vmax))
                        if p/vmax > .73:
                            text = "white"
                elif i == 4:
                    face = stages[stage]
                    text = "white" if stage == "3" else INK
                elif g == lead:
                    face,text = "#E4F4F0",TEAL
                else:
                    face = "#F6F8FA" if j%2==0 else "white"
                ax.add_patch(Rectangle((bounds[i],j),bounds[i+1]-bounds[i],1,
                                       facecolor=face,edgecolor="white",lw=1))
                ax.text(centers[i] if i else .004,j+.5,txt,ha="center" if i else "left",
                        va="center",color=text, weight="bold" if i==0 and g==lead else "normal")
    fig.text(.005,.104, "Minor salivary gland and whole blood show Wakefield PP.H4.  NA = unavailable.",
             color=MUTED)
    fig.text(.005,.043, "Phase is the highest Sjögren’s trial phase in Open Targets.  A dash means no drug listed.",color=MUTED)
    (peak, tissue) = max(pp,key=pp.get)
    tissue_name = {"blood":"whole blood", "minor_salivary_gland":"minor salivary gland"}[tissue]
    return describe(fig, "fig2", "GTEx colocalization and clinical trial phase",
        f"Across {len(pp)} GTEx expression and FinnGen disease comparisons, the highest PP.H4 was {max(pp.values()):.3f} for {peak} in {tissue_name}, below the {SHARING:.2f} threshold. "
        f"The heatmaps show the {len(hits)} MR hits and {len(clinical)} of {len(SPEC['pursued_clinical_targets'])} pursued clinical targets with FinnGen estimates, alongside the highest Sjögren’s trial phase in Open Targets.")


def build_figures():
    fg = screen("harmonized_instruments.tsv","gene_results")
    mvp = screen("replication_instruments.tsv","replication_results")
    assert len(fg) == SUMMARY["finngen_screened"] == SUMMARY["finngen_direction_pass"]
    assert len(mvp) == SUMMARY["mvp_screened"]
    assert all(r["passed"] for r in fg.values())
    assert sum(r["pav"] for r in fg.values()) == SUMMARY["finngen_pav"]
    assert sum(r["mhc"] for r in fg.values()) == SUMMARY["finngen_mhc"]
    matched = {g for g in fg.keys() & mvp.keys() if mvp[g]["passed"] and
               fg[g]["passed"] and fg[g]["variants"] == mvp[g]["variants"]}
    assert len(matched) == SUMMARY["same_instruments_passing_both"]
    hits = [g for g in fg if fg[g]["hit"]]
    assert hits == SUMMARY["finngen_hits"] == SUMMARY["hits_testable_in_mvp"]
    assert set(hits) <= matched
    replicated = [g for g in hits if fg[g]["b"] * mvp[g]["b"] > 0 and mvp[g]["p"] < ALPHA/len(hits)]
    assert replicated == SUMMARY["replicated_hits"] == []
    lead, = [g for g in hits if not fg[g]["mhc"]]
    assert lead == "CAMKK1" and AUDIT[lead]["tractable"] and not fg[lead]["pav"]
    assert fg[lead]["b"] * mvp[lead]["b"] < 0
    pp = posteriors()
    return [discovery(fg,mvp,hits,lead), evidence(fg,hits,lead,pp)]


def main():
    manifest = []
    for fig, entry in build_figures():
        for ext in ("pdf", "png"):
            dest = ROOT / entry[ext]
            render(fig, dest, ext)
            assert dest.stat().st_size > 0
        plt.close(fig)
        manifest.append(entry)
    (OUT / "figures_manifest.json").write_text(json.dumps(manifest,indent=2,ensure_ascii=False)+"\n")


if __name__ == "__main__":
    main()
