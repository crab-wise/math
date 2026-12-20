#!/usr/bin/env python3
"""Check the plotted artists and saved files against the verified study results."""
import io
import json
from math import log10
from pathlib import Path
import re
import sys

import numpy as np
from matplotlib.colors import LinearSegmentedColormap, to_rgb
from matplotlib.markers import MarkerStyle

sys.dont_write_bytecode = True
import make_figures as plot

ROOT = Path(__file__).resolve().parents[1]


def check_points(ax, groups, coordinates, legend):
    """Match each scatter collection to the records in its legend category."""
    for dots, (category, genes) in zip(ax.collections, groups, strict=True):
        marker = legend[category]
        style = MarkerStyle(marker.get_marker())
        path, = dots.get_paths()
        np.testing.assert_allclose(path.vertices, style.get_path().transformed(style.get_transform()).vertices)
        color, = dots.get_facecolors()
        np.testing.assert_allclose(color[:3], to_rgb(marker.get_color()))
        assert dots.get_visible() and color[3] > 0 and min(dots.get_sizes()) > 0
        points = dots.get_offsets()
        assert not np.ma.getmaskarray(points).any()
        np.testing.assert_allclose(points, [coordinates[g] for g in genes], rtol=1e-9, atol=1e-13)
        assert all(ax.viewLim.contains(x, y) for x, y in points)

    for axis in (ax.xaxis, ax.yaxis):
        labels = [float(t.get_text().replace("−", "-")) for t in axis.get_ticklabels()]
        np.testing.assert_allclose(labels, axis.get_ticklocs(), atol=1e-12)
    vertical, _ = ax.lines
    np.testing.assert_equal(vertical.get_xdata(), [0, 0])
    assert ax.get_xlabel() == "FinnGen MR effect (log OR)"


def check_screen(fig, fg, mvp, hits, data):
    a, b = fig.axes
    n, k = len(fg), len(hits)
    lead, = [g for g in hits if not fg[g]["in_mhc"]]
    assert data["target_evidence"][lead]["tractable"] and not fg[lead]["pav_flag"]
    for g in hits:
        assert fg[g]["instruments"] == mvp[g]["instruments"] and mvp[g]["steiger_pass"]
        assert mvp[g]["p_ivw_re"] >= .05 / k and not fg[g]["replicated"]
    assert fg[lead]["beta_ivw"] * mvp[lead]["beta_ivw"] < 0
    assert [t.get_text() for t in fig.texts] == [
        "A", "FinnGen R12 discovery", f"{n:,} plasma targets  ·  {k} hits at 5% FDR",
        "B", "MVP EUR replication", f"0 of {k} hits replicated with matched instruments"]

    keys = ["Other unflagged", "PAV only", "MHC only", "MHC + PAV", f"{lead} (tractable)"]
    key, = fig.legends
    assert [t.get_text() for t in key.get_texts()] == keys
    legend = dict(zip(keys, key.get_lines(), strict=True))
    assert len({m.get_color() for m in legend.values()}) == len(keys)
    categories = {(False, False): keys[0], (False, True): keys[1],
                  (True, False): keys[2], (True, True): keys[3]}
    category = {g: categories[r["in_mhc"], r["pav_flag"]] for g, r in fg.items()}
    category[lead] = keys[4]
    background = [(key, [g for g in fg if category[g] == key and g not in hits]) for key in keys[:4]]
    highlighted = [(category[g], [g]) for g in hits]
    discovery = {g: (r["beta_ivw"], -log10(r["p_ivw_re"])) for g, r in fg.items()}
    replication = {g: (fg[g]["beta_ivw"], mvp[g]["beta_ivw"]) for g in hits}
    check_points(a, background + highlighted, discovery, legend)
    check_points(b, highlighted, replication, legend)
    assert a.get_yscale() == "symlog" and a.yaxis.get_transform().linthresh == 5
    assert a.get_ylabel() == "−log₁₀ P (log scale above 5)"
    assert b.get_yscale() == "linear" and b.get_ylabel() == "MVP MR effect (log OR)"
    cutoff = -log10(.05 * k / n)
    assert a.lines[1].is_dashed()
    np.testing.assert_allclose(a.lines[1].get_ydata(), [cutoff, cutoff])
    np.testing.assert_equal(b.lines[1].get_ydata(), [0, 0])
    guide, *labels = a.texts
    assert guide.get_text() == "5% FDR"
    np.testing.assert_allclose(guide.xy[1], cutoff)
    assert {t.get_text() for t in b.texts} == set(hits)
    for texts, points in ((labels, discovery), (b.texts, replication)):
        for label in texts:
            gene = label.get_text()
            assert gene in hits and label.get_color() == legend[category[gene]].get_color()
            np.testing.assert_allclose(label.xy, points[gene], rtol=1e-9, atol=1e-13)


def check_heatmaps(fig, fg, hits, clinical, pp, audit):
    tissues = ("minor_salivary_gland", "blood")
    maximum = max(pp[g, t] for g in hits + clinical for t in tissues if (g, t) in pp)
    palette = LinearSegmentedColormap.from_list("PP.H4", ["#EDF6F5", "#8BD4C7", "#005952"])
    phases = {"–": "#F1F4F6", "2": "#FCE1C1", "2/3": "#F7BD85", "3": "#AC481D"}

    def number(v):
        if v is None:
            return "NA"
        return "<0.001" if v < .001 else f"{v:.3f}"

    for ax, genes in zip(fig.axes, (hits, clinical), strict=True):
        assert ax.get_ylim() == (len(genes), 0) and ax.get_xlim() == (0, 1)
        headers = ax.texts[:5]
        assert [h.get_text() for h in headers] == ["Target", "MR q", "Gland", "Blood", "Phase"]
        assert len(ax.patches) == len(ax.texts) - 5 == 5 * len(genes)
        for i, gene in enumerate(genes):
            drugs = audit[gene]["disease_drug_candidates"]
            stage = max((d["stage"] for d in drugs), default="–").removeprefix("PHASE_").replace("_", "/")
            values = [pp.get((gene, t)) for t in tissues]
            expected = [gene, number(fg[gene]["fdr_q"]), *map(number, values), stage]
            for j, value in enumerate(expected):
                cell = ax.patches[5*i+j]
                label = ax.texts[5*i+j+5]
                assert label.get_text() == value, (gene, j, value)
                assert cell.get_y() == i and cell.get_bbox().contains(*label.get_position())
                assert cell.get_x() <= headers[j].get_position()[0] < cell.get_bbox().xmax
                if j in (2, 3):
                    p = values[j-2]
                    color = "#F1F4F6" if p is None else palette(p / maximum)
                    np.testing.assert_allclose(cell.get_facecolor()[:3], to_rgb(color))
                if j == 4:
                    np.testing.assert_allclose(cell.get_facecolor()[:3], to_rgb(phases[stage]))


def check_files(figures, entries):
    tex = re.sub(r"(?<!\\)%.*", "", (ROOT / "main.tex").read_text())
    blocks = re.findall(r"\\begin\{figure\}(.*?)\\end\{figure\}", tex, re.S)
    for (fig, generated), entry, block in zip(figures, entries, blocks, strict=True):
        assert entry == generated and entry["title"] and entry["caption"]
        assert re.findall(r"\\includegraphics(?:\[.*?\])?\{([^}]+)\}", block) == [entry["pdf"]]
        assert r"\caption{" in block and r"\label{fig:" + entry["id"] + "}" in block
        for ext in ("pdf", "png"):
            path = ROOT / entry[ext]
            assert path == ROOT / "figures" / f"{entry['id']}.{ext}"
            assert path.is_file() and path.stat().st_size > 0, path
            buf = io.BytesIO()
            plot.render(fig, buf, ext)
            assert path.read_bytes() == buf.getvalue(), f"Stale or mismatched {path.name}"
        plot.plt.close(fig)
    return [" ".join(block.split()) for block in blocks]


def main():
    if not __debug__:
        raise RuntimeError("Figure verification requires Python assertions")
    spec = json.loads(plot.SPEC_FILE.read_text())
    data = json.loads(plot.RESULT.read_text())
    entries = json.loads((ROOT / "figures/figures_manifest.json").read_text())
    ids = [entry["id"] for entry in entries]
    assert ids == ["fig1", "fig2"]
    fg = {r["gene"]: r for r in sorted(data["gene_results"], key=lambda r: r["rank"])}
    mvp = {r["gene"]: r for r in data["replication_results"]}
    assert len(fg) == len(data["gene_results"]) >= spec["min_tested_genes"]
    assert len(mvp) == len(data["replication_results"]) >= spec["min_replication_genes"]
    assert all(r["tissue"] == "plasma" for r in fg.values())
    hits = [g for g, r in fg.items() if r["steiger_pass"] and r["fdr_q"] < .05]
    clinical = [g for g in spec["pursued_clinical_targets"] if g in fg]
    pp = {(r["gene"], r["tissue"]): r["PP_H4"] for r in data["coloc_results"]}
    assert len(pp) == len(data["coloc_results"]) and len({g for g, t in pp}) >= spec["min_coloc_loci"]
    assert max(pp.values()) < .80

    # Recompute MR and Wakefield results from TSVs, then compare artists to the independent JSON.
    figures = plot.build_figures()
    check_screen(figures[0][0], fg, mvp, hits, data)
    check_heatmaps(figures[1][0], fg, hits, clinical, pp, data["target_evidence"])
    first, second = check_files(figures, entries)
    mhc = sum(r["in_mhc"] for r in fg.values())
    assert f"Eight of {mhc} MHC targets and one of {len(fg)-mhc:,} non-MHC targets" in first
    assert sum(fg[g]["in_mhc"] for g in hits) == 8
    assert sum(fg[g]["beta_ivw"] * mvp[g]["beta_ivw"] > 0 for g in hits) == 5
    assert "Five estimates retained their sign" in first and f"P<0.05/{len(hits)}" in first
    assert len(hits) == len(clinical) == 9 and "nine of 18 clinical" in second
    assert len(spec["pursued_clinical_targets"]) == 18 and f"all {len(pp)} comparisons" in second
    for tissue, name in (("minor_salivary_gland", "gland"), ("blood", "blood")):
        peak, gene = max((v, g) for (g, t), v in pp.items() if t == tissue)
        assert f"{peak:.3f} in {name} ({gene})" in second and "below 0.80" in second
    print(json.dumps({"ok": True, "figure_ids": ids, "checks": [
        "Frozen spec, MR and Wakefield calculations", f"{len(fg)} discovery points and MHC/PAV flags",
        "FDR threshold, hit labels and matched MVP effects", "MR q values, tissue posteriors and trial phases",
        "Manifest, PDF and PNG renders", "TeX inclusions and captions"]}))


if __name__ == "__main__":
    main()
