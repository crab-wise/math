"""Check the two rendered matrices against the frozen spec and saved Z3 witnesses."""
import hashlib
import io
import json
import re
import subprocess
import xml.etree.ElementTree as ET
from pathlib import Path

from PIL import Image

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def read(path):
    return json.loads(path.read_bytes())


def key(clamps):
    return frozenset(clamps.items())


def sources():
    info = read(ROOT / "manifest.json")
    work = ROOT.parent.parent / "work" / ROOT.name
    if not work.is_dir():
        work = Path(info["work_dir"])
    verification = read(ROOT / "verify_result.json")
    raw = (work / info["spec_filename"]).read_bytes()
    assert verification["solved"] and verification["spec_sha256_ok"]
    assert hashlib.sha256(raw).hexdigest() == verification["actual_spec_sha256"]
    spec = json.loads(raw)
    cert = read(work / info["candidate_filename"])
    # This is the independent solver output, not the generator's enumeration.
    search = read(work / "compute/search.json")
    model = (work / spec["model_bnet_file"]).read_bytes()
    assert hashlib.sha256(model).hexdigest() == spec["model_bnet_sha256"] == search["model_sha256"]
    assert search["all_traps_contain_a_fixed_point"]
    cases = {key(case["clamps"]): case for case in search["cases"]}
    assert cases[key({})]["fixed_points"] == cert["fixed_points"]
    assert spec["pathogenic_predicate"] == "(v_Blimp1 & v_XBP1) | v_AID"
    assert spec["healthy_predicate"] == "v_Pax5 & !v_Blimp1 & !v_XBP1"
    return spec, cert, cases


def labels(point):
    p = (point["v_Blimp1"] and point["v_XBP1"]) or point["v_AID"]
    h = point["v_Pax5"] and not point["v_Blimp1"] and not point["v_XBP1"]
    return [int(p), int(h)]


def check_counts(fig, spec, cert, cases):
    assert spec["require_healthy_preservation"]
    assert fig["success"] == {"pathogenic_exactly": 0, "healthy_at_least": 1}
    rows = [{"v_CD40": 0}, {"v_NF_kB": 0}, {"v_AID": 0}]
    cols = [{"v_Pax5": 1}] + [
        {node: 0, **extra} for node in ("v_BCR", "v_ERK")
        for extra in ({"v_Blimp1": 0}, {"v_Bcl6": 1}, {"v_Bach2": 1})
    ]
    assert fig["row_clamps"] == rows and fig["column_clamps"] == cols
    grid = [[key(row | col) for col in cols] for row in rows]
    certified = cert["minimal_intervention_sets"]
    assert len(certified) == 21
    assert {k for row in grid for k in row} == {key(m["clamps"]) for m in certified}
    for row in grid:
        for k in row:
            case = cases[k]
            bits = [labels(point) for point in case["fixed_points"]]
            assert sum(p for p, h in bits) == case["pathogenic"] == 0
            assert sum(h for p, h in bits) == case["healthy"] >= 1
    for name in ("healthy", "pathogenic"):
        assert fig[name + "_counts"] == [[cases[k][name] for k in row] for row in grid]
    return (["Pair Triples with BCR⁻ Triples with ERK⁻",
             "Pax5⁺ Blimp1⁻ Bcl6⁺ Bach2⁺ Blimp1⁻ Bcl6⁺ Bach2⁺"],
            [("CD40⁻", 1), ("NF-κB⁻", 1), ("AID⁻", 1)], fig["healthy_counts"])


def check_states(fig, spec, cert, cases):
    nodes = "ERK NF_kB STAT3 Bcl6 Irf4 Bach2 Pax5 Blimp1 XBP1 AID".split()
    columns = "ERK NF-κB STAT3 Bcl6 IRF4 Bach2 Pax5 Blimp1 XBP1 AID P H"
    assert fig["columns"] == columns.split()
    assert cases[key({})]["pathogenic"] == 1 and fig["required_pathogenic_count"] == 0
    row_labels, matrix = [], []
    for group, test, audit in zip(fig["groups"], [None, *spec["clinical_perturbations"]],
                                  [None, *cert["clinical_audit"]], strict=True):
        clamps = test["target_clamps"] if test else {}
        assert group["clamps"] == clamps and all(bit == 0 for bit in clamps.values())
        label = " + ".join(n[2:].replace("_", "-") for n in clamps) or "Baseline"
        assert group["label"] == label
        case = cases[key(clamps)]
        points = case["fixed_points"]
        expected = [[point["v_" + n] for n in nodes] + labels(point) for point in points]
        assert sorted(group["rows"]) == sorted(expected), label
        p, h = (sum(row[j] for row in expected) for j in (-2, -1))
        assert (p, h) == (group["pathogenic_count"], group["healthy_count"])
        if test:
            assert test["name"] == audit["name"] and clamps == audit["target_clamps"]
            assert (p, h) == (audit["post_pathogenic_mts"], audit["post_healthy_mts"])
            assert group["criterion"] == test["published_clinical_effect"]
            assert group["criterion"] in ("reduces_pathogenic", "eliminates_pathogenic")
            assert p > 0 and group["verdict"] == audit["verdict"] == "CONTRADICTION"
        else:
            assert group["criterion"] is None and group["verdict"] is None
        row_labels.append((label, len(points)))
        matrix.extend(group["rows"])
    return ["Selected nodes Labels", "Clamped off " + columns], row_labels, matrix


def check_artwork(fig, tex, headers, groups, matrix):
    pdf, png = ROOT / fig["pdf"], ROOT / fig["png"]
    assert pdf.parent == png.parent == HERE and pdf.with_suffix(".png") == png
    assert pdf.suffix == ".pdf" and min(pdf.stat().st_size, png.stat().st_size) > 400
    assert fig["title"].strip() and fig["caption"].strip()
    assert re.search(r"\\includegraphics\s*(?:\[[^]]*\])?\s*\{" + re.escape(fig["pdf"]) + r"\}", tex)
    raster = subprocess.check_output(["pdftoppm", "-singlefile", "-r", "240", "-png", pdf])
    with Image.open(png) as image, Image.open(io.BytesIO(raster)) as ref:
        assert image.format == "PNG" and image.size == ref.size
        assert image.tobytes() == ref.tobytes(), f"{png.name} differs from the paper figure"

    # Recover labels and cells in spatial order, including labels spanning multiple rows.
    xml = subprocess.check_output(["pdftotext", "-bbox", pdf, "-"])
    page, = ET.fromstring(xml).findall(".//{*}page")
    lines = {}
    for word in page.findall(".//{*}word"):
        x, y, right, bottom = (float(word.get(k)) for k in ("xMin", "yMin", "xMax", "yMax"))
        assert 0 <= x < right <= float(page.get("width"))
        assert 0 <= y < bottom <= float(page.get("height"))
        lines.setdefault(round((y + bottom) / 2, 2), []).append((x, right, word.text))
    text, cells = [], []
    for y, words in sorted(lines.items()):
        words.sort()
        assert all(a[1] <= b[0] for a, b in zip(words, words[1:])), "Overlapping text"
        label = " ".join(w for _, _, w in words if not w.isdigit())
        values = [int(w) for _, _, w in words if w.isdigit()]
        if label:
            text.append((y, label))
        if values:
            cells.append((y, values))
    assert [label for _, label in text[:2]] == headers
    assert [values for _, values in cells] == matrix, pdf.name
    start = 0
    for (y, label), (expected, count) in zip(text[2:], groups, strict=True):
        midpoint = (cells[start][0] + cells[start + count - 1][0]) / 2
        assert label == expected and abs(y - midpoint) < 1, label
        start += count
    assert start == len(cells)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable the verification assertions")
    spec, cert, cases = sources()
    figures = read(HERE / "figures_manifest.json")
    assert [f["id"] for f in figures] == ["fig1", "fig2"]
    tex = re.sub(r"(?<!\\)%.*", "", (ROOT / "main.tex").read_text())
    for fig, check in zip(figures, (check_counts, check_states), strict=True):
        check_artwork(fig, tex, *check(fig, spec, cert, cases))
    print(json.dumps({"ok": True, "figure_ids": [f["id"] for f in figures],
                      "checks": ["frozen spec and model", "21 certified interventions",
                                 "baseline and four clinical audits", "PDF cells and labels",
                                 "240 dpi PNG agreement", "TeX inclusions"]}))


if __name__ == "__main__":
    main()
