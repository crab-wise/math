"""Rebuild the two figures from local, verified artifacts without fitting a model."""
import csv
import hashlib
import json
from pathlib import Path
import re

import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap, to_rgb
import numpy as np
from scipy.stats import kruskal, false_discovery_control

OUT = Path(__file__).resolve().parent
ROOT = OUT.parent
WORK = ROOT.parents[1] / "work" / ROOT.name
ATTEMPT = WORK / "attempt"


def read(path):
    return json.loads(path.read_bytes())


def table(name):
    with (ATTEMPT / (name + ".tsv")).open(newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


spec = read(WORK / "ProblemSpec.json")
audit = read(ROOT / "verify_result.json")
result = read(ATTEMPT / "results.json")
model = read(ATTEMPT / "frozen_signature.json")
assert spec["id"] == "sj-omics-molecular-endotyping-cross-cohort"
assert audit["solved"] and audit["actual_spec_sha256"] == digest(WORK / "ProblemSpec.json")
assert digest(ATTEMPT / "frozen_signature.json") == result["frozen_signature_sha256"]
assert result["n_permutations"] == spec["n_permutations"] == 2000
axes = model["axes"]
assert axes == ["ifn1_score", "bcell_score", "tcell_score", "myeloid_score"]
names = list(model["endotype_centroids"])
short = [name.split("_")[0] for name in names]
assert short == ["E1", "E2", "E3", "E4", "E5"]
centers = np.array([[c[a] for a in axes] for c in model["endotype_centroids"].values()])
validation = result["heldout_endotype_validation"]
series = spec["heldout_cohorts"]
assert series == [v["cohort"] for v in validation] == ["GSE66795", "GSE84844", "GSE173808"]
discovery = table("discovery_endotypes")
test = table("heldout_endotypes")
clinical = table("heldout_phenotypes")
assert len(discovery) == result["n_discovery"] and len(test) == len(clinical) == result["n_heldout"]
assert len(set(r["sample_id"] for r in discovery + test)) == len(discovery + test)
for r, p in zip(test, clinical):
    assert all(r[k] == p[k] for k in ("sample_id", "cohort", "assigned_endotype"))
    assert r["clinical_value"] == (p[r["clinical_trait"]] if p["case"] == "True" else "NA")

# Reassign every profile on all four axes before selecting two axes for display.
groups = [discovery] + [[r for r in test if r["cohort"] == s] for s in series]
sizes = [len(g) for g in groups]
n_blood = sum(sizes[:3])
assert n_blood == 793 and sizes[-1] == 114
data = []
for i, rows in enumerate(groups):
    z = np.array([[float(r[a]) for a in axes] for r in rows])
    distances = np.linalg.norm(z[:, None, :] - centers, axis=2)
    labels = distances.argmin(axis=1)
    assert np.array_equal(np.array(names)[labels], [r["assigned_endotype"] for r in rows])
    counts = np.bincount(labels, minlength=len(names))
    if not i:
        fit = np.array([r["fit_case"] == "True" for r in rows])
        assert fit.sum() == result["n_fit_cases"] == 541
        for j, name in enumerate(names):
            np.testing.assert_allclose(z[fit & (labels == j)].mean(0), centers[j], atol=1e-12)
            assert np.sum(fit & (labels == j)) == sum(result["discovery_profiles"][name][s] for s in spec["discovery_cohorts"])
        limit = np.quantile(distances.min(1)[fit], .95)
        assert np.isclose(limit, model["discovery_distance_p95"])
    else:
        v = validation[i-1]
        assert len(rows) == v["n_samples"]
        assert np.array_equal(counts, [v["endotype_profiles"][k]["n"] for k in names])
        assert (distances.min(1) > limit).sum() == v["n_above_discovery_distance_p95"]
    data.append((z, labels, counts))

cutoff = float(re.search(r"at least ([0-9.]+) discovery SD", result["drug_mapping_rule"])[1])
hypotheses = {}
for d in result["drug_target_audit"]:
    if d["purpose"] == "trial stratification hypothesis":
        hit = (centers[:, [axes.index(a) for a in d["axes"]]] >= cutoff).all(1)
        assert set(np.array(names)[hit]) == set(d["matched_endotypes"])
        hypotheses[d["drug"]] = hit
classes = {"IFNAR": ["anifrolumab"], "BAFF": ["ianalumab", "telitacicept"],
           "BTK": ["remibrutinib"], "CD40L": ["dazodalibep"],
           "JAK1": ["upadacitinib", "filgotinib"]}
assert set(hypotheses) == {d for drugs in classes.values() for d in drugs}
for drugs in classes.values():
    assert all(np.array_equal(hypotheses[d], hypotheses[drugs[0]]) for d in drugs)
matches = np.column_stack([hypotheses[g[0]] for g in classes.values()])


def perm_p(info):
    key = "donor_block_" if "donor_block_ge" in info else ""
    exceedances = info["donor_block_ge" if key else "permutation_ge"]
    p = (exceedances + 1) / (spec["n_permutations"] + 1)
    assert p == info[key + "permutation_p"]
    return p


q = false_discovery_control([perm_p(v) for v in validation], method="bh")
np.testing.assert_allclose(q, [v["primary_bh_q"] for v in validation])


def outcomes(index, trait):
    v = validation[index]
    primary = trait == v["clinical_trait"]
    info = v if primary else v["secondary_traits"][trait]
    rows = [p for p in clinical if p["cohort"] == v["cohort"] and
            p["case"] == "True" and p[trait] != "NA"]
    assert len(rows) == info["n_clinical"]
    assert len({r["donor"] for r in rows}) == info["n_donors"]
    values = []
    for name in names:
        a = np.array([float(r[trait]) for r in rows if r["assigned_endotype"] == name])
        stats = v["endotype_profiles"][name]["case_traits"][trait]
        assert len(a) == stats["n"] == info["group_sizes"].get(name, 0)
        if len(a):
            np.testing.assert_allclose(np.quantile(a, [.25, .5, .75]),
                                       [stats["quartiles"][0], stats["median"], stats["quartiles"][1]])
        values.append(a)
    assert np.isclose(kruskal(*(a for a in values if len(a))).statistic, info["kruskal_h"])
    return values, (q[index] if primary else perm_p(info))


ink, muted, rule = "#192e42", "#455c70", "#d6e0e7"
colors = ["#2666ad", "#008474", "#bc7906", "#c64443", "#8049a5"]
mpl.rcParams.update({"font.family": "DejaVu Sans", "font.size": 9.5, "text.color": ink,
                     "axes.labelcolor": ink, "xtick.color": muted, "ytick.color": muted,
                     "axes.spines.top": False, "axes.spines.right": False,
                     "axes.edgecolor": "#91a5b3", "axes.linewidth": .65,
                     "xtick.major.size": 2.5, "ytick.major.size": 2.5,
                     "xtick.major.width": .6, "ytick.major.width": .6,
                     "pdf.fonttype": 42, "figure.facecolor": "white", "axes.facecolor": "white"})
manifest = []


def save(fig, key, title, caption):
    assert "—" not in caption
    for ext in ["pdf", "png"]:
        path = OUT / f"{key}.{ext}"
        fig.savefig(path, dpi=240, bbox_inches="tight", pad_inches=.08, facecolor="white")
        assert path.stat().st_size > 0
    plt.close(fig)
    manifest.append(dict(id=key, pdf=f"figures/{key}.pdf", png=f"figures/{key}.png",
                         title=title, caption=caption))


def projection():
    fig = plt.figure(figsize=(7.1, 3.85))
    starts = [.085, .319, .553, .787]
    width = .204
    for i, (z, labels, counts) in enumerate(data):
        left = starts[i]
        ax = fig.add_axes([left, .62, width, .275])
        ax.set(xlim=(-1.5, 1.2), ylim=(-2.85, 2.35), xticks=[-1, 0, 1], yticks=[-2, 0, 2])
        assert np.all((z[:, 0] > -1.5) & (z[:, 0] < 1.2) & (z[:, 2] > -2.85) & (z[:, 2] < 2.35))
        ax.grid(color=rule, linewidth=.55)
        ax.set_axisbelow(True)
        if i == 0:
            ax.set_ylabel("T cell (SD)", labelpad=2)
        else:
            ax.tick_params(labelleft=False)
        ax.scatter(z[:, 0], z[:, 2], c=np.array(colors)[labels], s=8 if not i else 12,
                   alpha=.73 if not i else .86, edgecolors="white", linewidths=.22)
        title = "Discovery" if i == 0 else series[i-1]
        tissue = "Blood" if i < 3 else "Salivary"
        fig.text(left + width/2, .977, title, ha="center", weight="bold", fontsize=10.5)
        fig.text(left + width/2, .928, f"{tissue} · n = {len(z)}", ha="center", color=muted)
        # A strip shares the horizontal footprint of its cohort, independent of axis limits.
        strip = fig.add_axes([left, .904, width, .014])
        strip.set(xlim=(0, len(z)), ylim=(0, 1))
        strip.axis("off")
        strip.barh(np.full(len(counts), .5), counts, left=counts.cumsum()-counts,
                   height=1, color=colors, linewidth=0)
    fig.text(.535, .504, "Type I IFN (SD)", ha="center", fontsize=10)
    heat = fig.add_axes([.089, .002, .412, .326])
    trial = fig.add_axes([.537, .002, .46, .326])
    for ax, columns, label in [(heat, ["IFN-I", "B cell", "T cell", "Myeloid"], "Discovery centroids (SD)"),
                               (trial, list(classes), f"Trial targets (≥{cutoff:g} SD)")]:
        ax.set(xlim=(-.5, len(columns)-.5), ylim=(4.5, -.5), xticks=range(len(columns)),
               xticklabels=columns, yticks=[])
        ax.tick_params(top=False, bottom=False, labeltop=True, labelbottom=False, pad=0)
        ax.set_title(label, fontsize=10.5, weight="bold", pad=5)
        for spine in ax.spines.values():
            spine.set_visible(False)
    cmap = LinearSegmentedColormap.from_list("score", ["#235a90", "#fafafa", "#ac3826"])
    bound = np.max(abs(centers))
    heat.pcolormesh(np.arange(5)-.5, np.arange(6)-.5, centers, cmap=cmap, vmin=-bound,
                    vmax=bound, edgecolors="white", linewidth=.8)
    for j, name in enumerate(short):
        heat.scatter(-1.04, j, s=40, color=colors[j], clip_on=False, edgecolors="none")
        heat.text(-.6, j, name, ha="right", va="center", weight="bold", color=colors[j])
        for k, val in enumerate(centers[j]):
            heat.text(k, j, f"{val:.2f}".replace("-", "−"), ha="center", va="center",
                      color="white" if abs(val) > .72 else ink)
        trial.axhspan(j-.47, j+.47, color=("#edf2f5" if j % 2 == 0 else "#f8fafb"), lw=0)
    for state in [False, True]:
        yy, xx = np.where(matches == state)
        trial.scatter(xx, yy, color=ink if state else "#c7d2da", s=47 if state else 6, lw=0)
    save(fig, "fig1", "Sjögren’s endotypes across blood and salivary cohorts",
         f"Points and proportion strips show four-axis assignments for {n_blood} blood profiles and "
         f"{sizes[-1]} biopsies. The {sizes[0]} discovery profiles from {' and '.join(spec['discovery_cohorts'])} "
         f"include {result['n_fit_cases']} cases used for fitting and {sizes[0] - result['n_fit_cases']} controls "
         "scored afterward. Dark dots mark trial hypotheses requiring "
         f"≥{cutoff:g} SD on each indicated axis (both B and T cells for CD40L), without implying efficacy.")


def phenotypes():
    fig = plt.figure(figsize=(7.1, 3.8))
    panels = [
        (0, "fatigue_ordinal", "Fatigue", [1, 2, 3], (.7, 3.3)),
        (1, "ESSDAI", "ESSDAI (blood cohort)", [0, 4, 8, 12], (-1, 14)),
        (2, "IHC_CD45_percent", "Gland CD45 by IHC (%)", [0, 30, 60, 90], (-7, 99)),
        (1, "anti_SSA_GEO", "Anti-SSA (GEO scale)", [2, 4, 6, 8, 10], (.5, 11)),
        (1, "IgG_GEO", "IgG (GEO scale)", [10, 11, 12], (9.35, 12.2)),
        (2, "focus_score", "Gland focus score", [0, 4, 8, 12], (-1, 13))]
    for pos, (i, trait, title, ticks, limits) in enumerate(panels):
        values, p = outcomes(i, trait)
        row, col = divmod(pos, 3)
        assert (row == 0) == (trait == validation[i]["clinical_trait"])
        left, base, width, height = .075 + .333*col, .603 - .52*row, .25, .279
        ax = fig.add_axes([left, base, width, height])
        ax.set(xlim=(-.55, 4.55), ylim=limits, yticks=ticks, xticks=range(5), xticklabels=short)
        if trait == "fatigue_ordinal":
            ax.set_yticklabels(["Low", "Mid", "High"])
        ax.tick_params(axis="x", length=0, pad=3)
        ax.tick_params(axis="y", pad=2)
        ax.set_axisbelow(True)
        ax.grid(axis="y", color=rule, linewidth=.55)
        for j, (a, c, lab) in enumerate(zip(values, colors, ax.get_xticklabels())):
            lab.set_color(c)
            lab.set_weight("bold")
            ax.text(j, -.205, str(len(a)), ha="center", va="top", color=muted,
                    transform=ax.get_xaxis_transform())
            if len(a) == 0:
                continue
            assert limits[0] < a.min() <= a.max() < limits[1]
            if len(a) == 1:
                ax.scatter(j, a[0], s=28, color=c, marker="D", lw=0)
                continue
            fill = .7 + .3 * np.array(to_rgb(c))
            ax.boxplot(a, positions=[j], widths=.59, whis=1.5, manage_ticks=False, patch_artist=True,
                       boxprops=dict(facecolor=fill, edgecolor=c, linewidth=1.15),
                       whiskerprops=dict(color=c, linewidth=1), capprops=dict(color=c, linewidth=1),
                       medianprops=dict(color=ink, linewidth=1.6),
                       flierprops=dict(marker="o", markersize=3.6, markerfacecolor=c, markeredgewidth=0))
        ax.text(-.74, -.205, "n", style="italic", ha="right", va="top", color=muted,
                transform=ax.get_xaxis_transform())
        stat = "q" if not row else "P"
        value = f"{p:.4f}" if p < .01 else f"{p:.3f}"
        center = left + width/2
        fig.text(center, base+height+.07, title, ha="center", fontsize=10.5, weight="bold")
        fig.text(center, base+height+.018, f"{series[i]} · {stat} = {value}", ha="center", color=muted)
    gland = validation[2]
    save(fig, "fig2", "Clinical traits by held-out endotype",
         f"Only gland CD45 separated endotypes among the three primary outcomes "
         f"({gland['n_clinical']} biopsies from {gland['n_donors']} donors, donor-blocked "
         f"BH q = {q[2]:.4f}). Boxes show case medians and quartiles with 1.5 IQR whiskers, "
         "outlier dots and singleton diamonds, with adjusted permutation q above and exploratory "
         "permutation P below.")


if __name__ == "__main__":
    projection()
    phenotypes()
    (OUT / "figures_manifest.json").write_text(json.dumps(manifest, ensure_ascii=False, indent=2) + "\n")
