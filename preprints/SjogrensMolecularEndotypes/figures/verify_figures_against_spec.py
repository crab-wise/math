#!/usr/bin/env python3
"""Check the published figures against the frozen audit, without refitting.

Expected values come only from the certified inputs. The plotting program is
run as the subject of the test in a temporary tree. Its Matplotlib artists
are measured directly and both output formats compared with the originals.
"""
import csv
import hashlib
import json
import math
import re
import runpy
import shutil
import sys
import tempfile
from collections import Counter, defaultdict
from pathlib import Path
from unittest.mock import patch

import matplotlib as mpl
mpl.use("Agg")
import numpy as np
from matplotlib.colors import to_rgba
from matplotlib.figure import Figure
from matplotlib.markers import MarkerStyle
from scipy.stats import rankdata

FIG = Path(__file__).resolve().parent
ROOT = FIG.parent
WORK = ROOT.parents[1] / "work" / ROOT.name
ATTEMPT = WORK / "attempt"
IDS = ["fig1", "fig2"]
# The certificate reports the spec digest and results reports the model digest.
# Pin the remaining inputs from this verified attempt too. Aggregated profiles
# alone cannot certify individual sample coordinates or outliers.
WITNESSES = {
    "results.json": "f83294104d0ad98d2407b30c6107b3ff17dffe41918c01f1cb6778c5fda7eadc",
    "discovery_endotypes.tsv": "02f69a2af3d14e5b6a12486d405ebc4f4e71a0f44a98975c4c2e23b1085e8f82",
    "heldout_endotypes.tsv": "f73ad592eea69dbcc639279790bcb44ba4ba8d808a678f2abc89a7361b39a48b",
    "heldout_phenotypes.tsv": "abcb3484ed072737f7088200e2579b643136c85e70cbca1999548246745d92a7",
}
AXES = ["ifn1_score", "bcell_score", "tcell_score", "myeloid_score"]
# Display conventions of the two published figures.
COLORS = ["#2666ad", "#008474", "#bc7906", "#c64443", "#8049a5"]
INK = "#192e42"
PANELS = [
    ("GSE66795", "fatigue_ordinal", "Fatigue", [1, 2, 3], (.7, 3.3)),
    ("GSE84844", "ESSDAI", "ESSDAI (blood cohort)", [0, 4, 8, 12], (-1, 14)),
    ("GSE173808", "IHC_CD45_percent", "Gland CD45 by IHC (%)", [0, 30, 60, 90], (-7, 99)),
    ("GSE84844", "anti_SSA_GEO", "Anti-SSA (GEO scale)", [2, 4, 6, 8, 10], (.5, 11)),
    ("GSE84844", "IgG_GEO", "IgG (GEO scale)", [10, 11, 12], (9.35, 12.2)),
    ("GSE173808", "focus_score", "Gland focus score", [0, 4, 8, 12], (-1, 13)),
]
CHECKS = []


def require(condition, label):
    if not condition:
        raise ValueError(label)


def exact(actual, expected, label):
    require(not np.ma.is_masked(actual), label + " masked data")
    np.testing.assert_array_equal(actual, expected, err_msg=label)


def close(actual, expected, label):
    # Roundoff allowance only for recomputed floating point reductions.
    np.testing.assert_allclose(actual, expected, rtol=0, atol=1e-12,
                               equal_nan=False, err_msg=label)


def read(path):
    return json.loads(path.read_bytes())


def table(name):
    with (ATTEMPT / (name + ".tsv")).open(newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def inputs():
    audit = read(ROOT / "verify_result.json")
    spec = read(WORK / "ProblemSpec.json")
    result = read(ATTEMPT / "results.json")
    model = read(ATTEMPT / "frozen_signature.json")
    require(audit["solved"] and audit["build_ok"] and audit["spec_sha256_ok"]
            and not audit["incomplete_count"] and str(ATTEMPT / "results.json") in audit["certificates"],
            "missing successful verification of this candidate")
    for name, digest in {**WITNESSES, "../ProblemSpec.json": audit["actual_spec_sha256"],
                         "frozen_signature.json": result["frozen_signature_sha256"]}.items():
        require(hashlib.sha256((ATTEMPT / name).read_bytes()).hexdigest() == digest,
                f"{name} differs from verified input")
    require(spec["slug"] == ROOT.name and spec["id"] == "sj-omics-molecular-endotyping-cross-cohort"
            and spec["analysis_mode"] == result["analysis_mode"] == "molecular_endotyping"
            and result["status"] == "completed", "spec and candidate identity")
    require(spec["permutation_seed"] == result["permutation_seed"] == model["seed"]
            and spec["n_permutations"] == result["n_permutations"], "permutation parameters")
    require(model["axes"] == AXES and len(model["genes"]) >= spec["min_signature_genes"]
            and len(model["endotype_centroids"]) >= spec["min_endotypes"]
            and model["discovery_profiles"] == result["discovery_profiles"], "signature")
    require(spec["discovery_cohorts"] == list(model["discovery_cases"])
            and spec["heldout_cohorts"] == spec["heldout_eval_strata"]
            == [v["cohort"] for v in result["heldout_endotype_validation"]]
            == [p[0] for p in PANELS[:3]]
            and model["primary_traits"] == {p[0]: p[1] for p in PANELS[:3]},
            "cohorts and primary outcomes")
    CHECKS.append("verification certificate, frozen input digests, cohorts and model parameters")
    return spec, result, model


def profiles(spec, result, names, centers, model):
    discovery = table("discovery_endotypes")
    held = table("heldout_endotypes")
    clinical = table("heldout_phenotypes")
    require(len(discovery) == result["n_discovery"] and len(held) == len(clinical) == result["n_heldout"]
            and len({r["sample_id"] for r in discovery + held}) == len(discovery + held),
            "sample inventory")
    fit = np.array([r["fit_case"] == "True" for r in discovery])
    for flag, key in [(True, "discovery_cases"), (False, "excluded_controls")]:
        require(Counter(r["cohort"] for r in discovery if r["fit_case"] == str(flag)) == model[key],
                key)
    require(fit.sum() == result["n_fit_cases"], "fit population")
    for r, p in zip(held, clinical):
        trait = model["primary_traits"][p["cohort"]]
        tissues = {"labial gland", "parotid gland"} if p["cohort"] == "GSE173808" else {"whole blood"}
        require(all(r[k] == p[k] for k in ("cohort", "sample_id", "assigned_endotype"))
                and p["tissue"] in tissues and p["case"] in ("True", "False")
                and r["clinical_trait"] == trait
                and r["clinical_value"] == (p[trait] if p["case"] == "True" else "NA"),
                "phenotype linkage " + r["sample_id"])
    groups = []
    for v in [None] + result["heldout_endotype_validation"]:
        cohort = v["cohort"] if v else "Discovery"
        rows = [r for r in held if r["cohort"] == cohort] if v else discovery
        meta = [r for r in clinical if r["cohort"] == cohort] if v else discovery
        z = np.array([[float(r[a]) for a in AXES] for r in rows])
        distances = np.sqrt(((z[:, None] - centers) ** 2).sum(axis=2))
        codes = distances.argmin(axis=1)
        exact(np.asarray(names)[codes], [r["assigned_endotype"] for r in rows], cohort)
        nearest = distances.min(axis=1)
        close(nearest, [float(r["nearest_distance"]) for r in meta], cohort + " distances")
        if v:
            cases = np.array([p["case"] == "True" for p in meta])
            require(len(rows) == v["n_samples"] >= spec["required_cohort_min_samples"][cohort]
                    and cases.sum() == v["n_cases"]
                    and (nearest > model["discovery_distance_p95"]).sum() == v["n_above_discovery_distance_p95"],
                    cohort + " population and transfer distances")
        else:
            close(np.quantile(nearest[fit], .95), model["discovery_distance_p95"], "distance bound")
            close(z[fit].mean(0), np.zeros(len(AXES)), "discovery means")
            close(z[fit].std(0), np.ones(len(AXES)), "discovery SDs")
        for j, name in enumerate(names):
            member = codes == j
            if v:
                prof = v["endotype_profiles"][name]
                for mask, count, key in [(member, "n", "pathway_means"),
                                         (member & cases, "n_cases", "case_pathway_means")]:
                    require(mask.sum() == prof[count], cohort + " " + name + " " + count)
                    if mask.any():
                        close(z[mask].mean(0), [prof[key][a] for a in AXES], cohort + " " + key)
            else:
                close(z[member & fit].mean(0), centers[j], name + " fitted centroid")
                for s in spec["discovery_cohorts"]:
                    count = sum(rows[k]["cohort"] == s for k in np.flatnonzero(member & fit))
                    require(count == result["discovery_profiles"][name][s], s + " " + name)
        groups.append((cohort, z, codes))
        CHECKS.append(f"{cohort} four-axis assignments and profile statistics (n={len(rows)})")
    return groups, clinical


def targets(spec, result, centroids):
    cutoff = float(re.search(r"at least (\d+(?:\.\d+)?) discovery SD", result["drug_mapping_rule"])[1])
    classes = {"IFNAR": ["anifrolumab"], "BAFF": ["ianalumab", "telitacicept"],
               "BTK": ["remibrutinib"], "CD40L": ["dazodalibep"],
               "JAK1": ["upadacitinib", "filgotinib"]}
    drugs = [d for d in result["drug_target_audit"] if d["purpose"] == "trial stratification hypothesis"]
    require(Counter(d["drug"] for d in drugs) == Counter(sum(classes.values(), [])), "trial drug coverage")
    matches = {}
    for d in drugs:
        require(d["disease_id"] == spec["opentargets_disease_id"] and d["axes"], d["drug"])
        scores = {n: {a: c[a] for a in d["axes"]} for n, c in centroids.items()}
        hits = {n: x for n, x in scores.items() if min(x.values()) >= cutoff}
        require(hits == d["matched_endotypes"], d["drug"] + " target witnesses")
        matches[d["drug"]] = [n in hits for n in centroids]
    for group in classes.values():
        require(all(matches[g] == matches[group[0]] for g in group), "inconsistent class " + str(group))
    CHECKS.append("trial target thresholds and matched centroids for all seven hypotheses")
    return cutoff, list(classes), np.array([matches[g[0]] for g in classes.values()]).T


def permutation(rows, values, labels, info, spec, gland):
    # Twice the centered midranks give exact integer comparisons including ties.
    ranks = (2 * rankdata(values) - len(rows) - 1).astype(int)
    groups = [np.flatnonzero(labels == j) for j in np.unique(labels)]
    sizes = list(map(len, groups))
    scale = math.lcm(*sizes)
    weights = [scale // n for n in sizes]

    def score(r, partitions):
        return sum(w * int(r[g].sum()) ** 2 for w, g in zip(weights, partitions))

    observed = score(ranks, groups)
    close((len(rows)-1) * observed / (scale * int(ranks @ ranks)), info["kruskal_h"], "Kruskal H")
    rng = np.random.default_rng(spec["permutation_seed"])
    draws = spec["n_permutations"]
    if gland:
        by_donor = defaultdict(dict)
        for i, row in enumerate(rows):
            sites = by_donor[row["donor"]]
            require(row["tissue"] not in sites, "duplicate gland per donor")
            sites[row["tissue"]] = i
        patterns = defaultdict(list)
        for donor in sorted(by_donor):
            sites = by_donor[donor]
            key = tuple(sorted(sites))
            patterns[key].append([sites[t] for t in key])
        require([dict(sites=list(k), n=len(patterns[k])) for k in sorted(patterns)]
                == info["donors_by_observed_site_pattern"], "donor blocks")
        blocks = [np.array(patterns[k]) for k in sorted(patterns)]
        ge = 0
        for _ in range(draws):
            shuffled = np.empty_like(ranks)
            for block in blocks:
                shuffled[block] = ranks[block[rng.permutation(len(block))]]
            ge += score(shuffled, groups) >= observed
        count_key, p_key = "donor_block_ge", "donor_block_permutation_p"
    else:
        partitions = np.split(np.arange(len(rows)), np.cumsum(sizes)[:-1])
        ge = sum(score(rng.permutation(ranks), partitions) >= observed for _ in range(draws))
        count_key, p_key = "permutation_ge", "permutation_p"
    p = (ge + 1) / (draws + 1)
    require(ge == info[count_key] and p == info[p_key], p_key + " and exceedances")
    return p


def outcomes(spec, result, clinical, names):
    validations = {v["cohort"]: v for v in result["heldout_endotype_validation"]}
    panels, probs = [], []
    for i, (cohort, trait, *_) in enumerate(PANELS):
        v = validations[cohort]
        require((i < 3) == (trait == v["clinical_trait"]), trait + " primary status")
        info = v if i < 3 else v["secondary_traits"][trait]
        rows = [p for p in clinical if p["cohort"] == cohort and p["case"] == "True" and p[trait] != "NA"]
        require(len(rows) == info["n_clinical"] and len({r["donor"] for r in rows}) == info["n_donors"]
                and Counter(r["assigned_endotype"] for r in rows) == info["group_sizes"], trait + " counts")
        values = np.array([float(r[trait]) for r in rows])
        labels = np.array([names.index(r["assigned_endotype"]) for r in rows])
        samples = [values[labels == j] for j in range(len(names))]
        for name, sample in zip(names, samples):
            stats = v["endotype_profiles"][name]["case_traits"][trait]
            require(len(sample) == stats["n"], trait + " " + name)
            if len(sample):
                exact(np.quantile(sample, [.25, .5, .75]),
                      [stats["quartiles"][0], stats["median"], stats["quartiles"][1]], trait + " quartiles")
                close(sample.mean(), stats["mean"], trait + " mean")
        probs.append(permutation(rows, values, labels, info, spec, cohort == "GSE173808"))
        panels.append(samples)
        CHECKS.append(f"{trait} case distributions, H and {spec['n_permutations']} permutations")
    order = np.argsort(probs[:3])
    adjusted = 1.
    for rank in range(3, 0, -1):
        i = order[rank-1]
        adjusted = min(adjusted, probs[i] * 3 / rank)
        close(adjusted, result["heldout_endotype_validation"][i]["primary_bh_q"], "primary BH")
        probs[i] = adjusted
    CHECKS.append("Benjamini-Hochberg adjustment across three primary endpoints")
    return panels, probs


def texts(labels):
    return [label.get_text() for label in labels]


def check_projection(fig, groups, centers, short, target_data):
    cutoff, classes, matches = target_data
    require(len(fig.axes) == 2 * len(groups) + 2, "fig1 panel count")
    headings = []
    palette = np.array([to_rgba(c)[:3] for c in COLORS])
    for i, (cohort, z, codes) in enumerate(groups):
        ax, strip = fig.axes[2*i:2*i+2]
        tissue = "Salivary" if cohort == "GSE173808" else "Blood"
        headings.extend([cohort, f"{tissue} · n = {len(z)}"])
        points, = ax.collections
        exact(points.get_offsets(), z[:, [0, 2]], cohort + " IFN and T cell projection")
        exact(points.get_facecolors()[:, :3], palette[codes], cohort + " point colors")
        exact(ax.get_xlim(), (-1.5, 1.2), cohort + " horizontal scale")
        exact(ax.get_ylim(), (-2.85, 2.35), cohort + " vertical scale")
        counts = np.bincount(codes, minlength=len(short))
        exact(strip.get_xlim(), (0, len(z)), cohort + " strip scale")
        exact([bar.get_width() for bar in strip.patches], counts, cohort + " counts")
        exact([bar.get_x() for bar in strip.patches], np.cumsum(counts)-counts, cohort + " offsets")
        exact([bar.get_facecolor()[:3] for bar in strip.patches], palette, cohort + " strip colors")
    require(texts(fig.texts) == headings + ["Type I IFN (SD)"]
            and fig.axes[0].get_ylabel() == "T cell (SD)", "fig1 cohort and axis labels")
    heat, trial = fig.axes[-2:]
    require(texts(heat.get_xticklabels()) == ["IFN-I", "B cell", "T cell", "Myeloid"]
            and texts(trial.get_xticklabels()) == classes
            and trial.get_title() == f"Trial targets (≥{cutoff:g} SD)", "fig1 column labels")
    exact(heat.collections[0].get_array().reshape(centers.shape), centers, "centroid heatmap")
    labels = []
    for name, row in zip(short, centers):
        labels.append(name)
        labels.extend(f"{v:.2f}".replace("-", "−") for v in row)
    require(texts(heat.texts) == labels, "centroid labels")
    exact([key.get_facecolors()[0, :3] for key in heat.collections[1:]], palette, "endotype key")
    require(len(trial.collections) == 2, "trial target layers")
    for dots, state in zip(trial.collections, [False, True]):
        exact(dots.get_offsets(), np.argwhere(matches == state)[:, ::-1], "trial target positions")
        exact(dots.get_facecolors(), [to_rgba(INK if state else "#c7d2da")], "trial target colors")
    CHECKS.append("fig1 projections, endotype colors and proportions, centroids and trial targets")


def check_box(box, lines, j, values, label):
    q1, median, q3 = np.quantile(values, [.25, .5, .75])
    span = 1.5 * (q3 - q1)
    lo = min(q1, values[values >= q1 - span].min())
    hi = max(q3, values[values <= q3 + span].max())
    outliers = values[(values < lo) | (values > hi)]
    vertices = box.get_path().vertices
    close(vertices[:, 0].min() + vertices[:, 0].max(), 2*j, label + " box position")
    exact([vertices[:, 1].min(), vertices[:, 1].max()], [q1, q3], label + " quartiles")
    exact(box.get_edgecolor(), to_rgba(COLORS[j]), label + " box color")
    lower, upper, low_cap, high_cap, mid, dots = lines
    exact([line.get_ydata() for line in (lower, upper, low_cap, high_cap, mid)],
          [[q1, lo], [q3, hi], [lo, lo], [hi, hi], [median, median]], label + " whiskers and median")
    exact(np.sort(dots.get_ydata()), np.sort(outliers), label + " outliers")
    exact(dots.get_xdata(), np.full(len(outliers), j), label + " outlier positions")


def check_phenotypes(fig, panels, probs, short):
    require(len(fig.axes) == len(PANELS), "fig2 panel count")
    diamond = MarkerStyle("D")
    headings = []
    for i, (ax, samples, p, config) in enumerate(zip(fig.axes, panels, probs, PANELS)):
        cohort, trait, title, ticks, limits = config
        stat = "q" if i < 3 else "P"
        value = f"{p:.4f}" if p < .01 else f"{p:.3f}"
        headings.extend([title, f"{cohort} · {stat} = {value}"])
        exact(ax.get_ylim(), limits, trait + " bounds")
        exact(ax.get_yticks(), ticks, trait + " scale")
        exact(ax.get_xticks(), np.arange(len(short)), trait + " positions")
        require(texts(ax.get_xticklabels()) == short
                and texts(ax.texts) == [str(len(a)) for a in samples] + ["n"], trait + " counts")
        if trait == "fatigue_ordinal":
            require(texts(ax.get_yticklabels()) == ["Low", "Mid", "High"], "fatigue scale")
        boxes = singles = 0
        for j, a in enumerate(samples):
            label = trait + " " + short[j]
            if len(a) == 1:
                dot = ax.collections[singles]
                exact(dot.get_offsets(), [[j, a[0]]], label + " singleton")
                exact(dot.get_facecolors(), [to_rgba(COLORS[j])], label + " singleton color")
                exact(dot.get_paths()[0].vertices, diamond.get_path().transformed(
                    diamond.get_transform()).vertices, label + " diamond")
                singles += 1
            elif len(a) > 1:
                check_box(ax.patches[boxes], ax.lines[6*boxes:6*boxes+6], j, a, label)
                boxes += 1
        require(len(ax.patches) == boxes and len(ax.lines) == 6*boxes
                and len(ax.collections) == singles, trait + " displayed groups")
    require(texts(fig.texts) == headings, "fig2 traits, cohorts and displayed q and P values")
    CHECKS.append("fig2 scales, counts, quartiles, medians, whiskers, outliers, singletons and labels")


def check_render(groups, centers, short, target_data, panels, probs):
    # Recreate the plotter's relative paths without touching published outputs.
    with tempfile.TemporaryDirectory() as tmp, mpl.rc_context():
        paper = Path(tmp) / "discoveries" / ROOT.name
        out = paper / "figures"
        out.mkdir(parents=True)
        (Path(tmp) / "work").symlink_to(WORK.parent, target_is_directory=True)
        (paper / "verify_result.json").symlink_to(ROOT / "verify_result.json")
        script = shutil.copy2(FIG / "make_figures.py", out)
        figures = {}
        savefig = Figure.savefig

        def capture(fig, path, *args, **kwargs):
            figures[Path(path).stem] = fig
            return savefig(fig, path, *args, **kwargs)

        with patch.object(Figure, "savefig", capture):
            runpy.run_path(str(script), run_name="__main__")
        check_projection(figures["fig1"], groups, centers, short, target_data)
        check_phenotypes(figures["fig2"], panels, probs, short)
        manifest = read(FIG / "figures_manifest.json")
        require(manifest == read(out / "figures_manifest.json")
                and [entry["id"] for entry in manifest] == IDS, "figure manifest")
        tex = (ROOT / "main.tex").read_text()
        for entry in manifest:
            key = entry["id"]
            require(entry["title"] and entry["caption"] and "{" + entry["pdf"] + "}" in tex,
                    key + " publication metadata")
            for ext in ("png", "pdf"):
                name = f"{key}.{ext}"
                require(entry[ext] == f"figures/{name}", name + " manifest path")
                actual, expected = (FIG / name).read_bytes(), (out / name).read_bytes()
                if ext == "pdf":
                    # Only the PDF writer's wall-clock timestamp may differ.
                    stamp = rb"/CreationDate \(D:\d{14}Z\)"
                    actual, a = re.subn(stamp, b"", actual)
                    expected, b = re.subn(stamp, b"", expected)
                    require(a == b == 1, name + " creation timestamp")
                require(actual and actual == expected, name + " differs from checked render")
                CHECKS.append(name + " matches checked render")
        CHECKS.append("figure manifest, captions and paper references")


def main():
    CHECKS.clear()
    try:
        spec, result, model = inputs()
        centroids = model["endotype_centroids"]
        names = list(centroids)
        short = [name.split("_")[0] for name in names]
        centers = np.array([[c[a] for a in AXES] for c in centroids.values()])
        groups, clinical = profiles(spec, result, names, centers, model)
        target_data = targets(spec, result, centroids)
        panels, probs = outcomes(spec, result, clinical, names)
        check_render(groups, centers, short, target_data, panels, probs)
    except Exception as exc:
        print(json.dumps({"ok": False, "checks": CHECKS, "error": f"{type(exc).__name__}: {exc}"}))
        return 1
    print(json.dumps({"ok": True, "checks": CHECKS}))
    return 0


if __name__ == "__main__":
    sys.exit(main())
