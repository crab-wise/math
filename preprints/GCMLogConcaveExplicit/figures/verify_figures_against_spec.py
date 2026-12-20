#!/usr/bin/env python3
"""Independent headless verifier of GCMLogConcaveExplicit figures, data, TeX, and 256-bit Arb certificate."""
from dataclasses import replace
from decimal import Decimal
from fractions import Fraction as Q
from hashlib import sha256
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PAPER = HERE.parent
WORK = PAPER.parents[1] / "work" / "GCMLogConcaveExplicit"

sys.dont_write_bytecode = True
sys.path.insert(0, str(WORK))
import flint  # noqa: E402
from flint import arb  # noqa: E402
import spec_encoder as se  # noqa: E402


def require(condition: bool, message: str) -> None:
    if not condition:
        raise AssertionError(message)


def read_json(path: Path, digest: str | None = None):
    data = path.read_bytes()
    if digest:
        require(sha256(data).hexdigest() == digest, f"changed verified input {path.name}")
    return json.loads(data)


def main() -> None:
    checks: list[str] = []

    spec = read_json(
        WORK / "ProblemSpec.json",
        "ac4a31609816c54a40170e80649e3c3a7b90a401342cde2754f30041018d6b43",
    )
    cand = read_json(
        WORK / "attempt/candidate.json",
        "53cfc63ebedad0d1b3676c8c7d2c0670e28fdbafc7e37af797b60fc0fea5de4a",
    )
    w_raw = read_json(
        WORK / cand["artifact"],
        "562d5351310879365817f567360c9b5e4b96251316e3780e1e7ec8a48b971212",
    )
    deriv_raw = read_json(WORK / "attempt/derivatives.json")
    receipt = read_json(WORK / cand["receipt"])
    verify_res = read_json(PAPER / "verify_result.json")
    encoder = WORK / "spec_encoder.py"
    require(
        sha256(encoder.read_bytes()).hexdigest() == spec["frozen_companion_hashes"][encoder.name],
        "changed frozen spec_encoder.py",
    )
    require(
        verify_res["solved"] is True
        and verify_res["spec_sha256_ok"] is True
        and verify_res["metrics"]["arb_out"] == receipt
        and receipt["ok"] is True,
        "verify_result.json disagrees with receipt",
    )
    checks.append("frozen_spec_and_witness_hashes_verified")

    tex_raw = (PAPER / "main.tex").read_text(encoding="utf-8")
    tex_nocomment = re.sub(r"(?<!\\)%[^\n]*", "", tex_raw)
    body = tex_nocomment.split(r"\begin{document}")[1].split(r"\end{document}")[0]
    includes = re.findall(r"\\includegraphics\*?\s*(?:\[[^\]]*\]\s*)?\{([^{}]+)\}", body)
    manifest = read_json(HERE / "figures_manifest.json")
    require(isinstance(manifest, list) and len(manifest) == 2, "expected 2 figures in figures_manifest.json")
    figure_ids: list[str] = []
    expected_pdfs: list[str] = []
    for entry in manifest:
        fid = entry["id"]
        figure_ids.append(fid)
        for ext in ("pdf", "png"):
            rel = entry[ext]
            fp = PAPER / rel
            require(fp.is_file() and not fp.is_symlink() and fp.stat().st_size > 1000, f"missing/tiny {rel}")
        expected_pdfs.append(entry["pdf"])
    require(sorted(includes) == sorted(expected_pdfs), f"TeX includegraphics {includes} != manifest {expected_pdfs}")
    checks.append(f"figures_manifest_and_tex_embedding_verified({','.join(figure_ids)})")

    fig_data = read_json(HERE / "figures_data.json")
    w = se.parse_witness(w_raw, spec["spec_params"])
    atoms = w.atoms
    t1, s0 = w.t1, w.s0
    t0 = t1 + s0
    sig2 = 2 * t1

    require(len(fig_data["atoms"]) == 15 == len(atoms), "plotted atom count mismatch")
    for plotted, (a_q, wt_q) in zip(fig_data["atoms"], atoms):
        require(Q(plotted["a"]) == a_q and Q(plotted["w"]) == wt_q, "plotted atom mismatch")
        require(abs(plotted["a_float"] - float(a_q)) < 1e-12, "atom x float drift")
        require(abs(plotted["w_float"] - float(wt_q)) < 1e-12, "atom w float drift")
    checks.append("fig1a_15_atoms_exact_match")

    flint.ctx.prec = 128
    s2_b = se.ball(sig2)
    norm_t1 = (arb.pi() * se.ball(4 * t1)).rsqrt()
    dens_map = dict(zip(fig_data["density_grid"]["x"], fig_data["density_grid"]["g_t1"]))
    curv_map = dict(zip(fig_data["curvature_grid"]["x"], fig_data["curvature_grid"]["log_g_dd"]))
    for x_chk in (0.0, 1.0, 3.6, 7.8, 12.0):
        xb = arb(x_chk)
        ws = [se.ball(wt) * (-(xb - se.ball(a)) ** 2 / (2 * s2_b)).exp() for a, wt in atoms]
        Z = sum(ws)
        g_true = float((norm_t1 * Z).mid())
        mean = sum(se.ball(a) * wi for (a, _), wi in zip(atoms, ws)) / Z
        var = sum((se.ball(a) - mean) ** 2 * wi for (a, _), wi in zip(atoms, ws)) / Z
        curv_true = float(((var - s2_b) / (s2_b * s2_b)).mid())
        require(curv_true < 0.0, f"curvature non-negative at {x_chk}")
        if x_chk in dens_map:
            require(abs(dens_map[x_chk] - g_true) < 1e-10, f"density mismatch at {x_chk}")
        require(abs(curv_map[x_chk] - curv_true) < 1e-10, f"curvature mismatch at {x_chk}")
    require(all(v < 0.0 for v in fig_data["curvature_grid"]["log_g_dd"]), "non-negative curvature in grid")
    checks.append("fig1_density_and_curvature_arb_verified")

    pos_cells = [(lo, hi) for lo, hi in w.lc_cells if lo >= 0]
    require(len(pos_cells) == 307 == len(fig_data["lc_cells_pos"]), "lc_cells count mismatch")
    for (lo, hi), cell in zip(pos_cells, fig_data["lc_cells_pos"]):
        require(abs(cell["lo"] - float(lo)) < 1e-12 and abs(cell["hi"] - float(hi)) < 1e-12, "cell bounds mismatch")
        require(cell["R_upper"] < -1e-6, f"cell R_upper not < -1e-6 on [{lo},{hi}]")
    require(fig_data["max_R_upper"] < -1e-6, "max_R_upper not < -1e-6")
    checks.append("fig1b_307_dyadic_lc_cells_verified")

    sd = {d["m"]: d for d in fig_data["signed_derivatives"]}
    require(sorted(sd.keys()) == list(range(1, 16)), "expected m=1..15 in signed_derivatives")
    flint.ctx.prec = 64
    for m in range(1, 6):
        w_m = replace(w, m=m)
        fin = se.finite_part(w_m, t0)
        tail = se.gaussian_tail(atoms, t0, m, w.radius)
        Dm = se.ball(math.factorial(m) / (t0 ** m))
        sb = ((-1) ** m) * (fin + arb(0, tail)) * Dm
        require(sb.lower() > 0 and sd[m]["value"] > 0, f"m={m} positivity failed")
        require(abs(sd[m]["value"] - float(sb.mid())) <= 1e-6 * max(1.0, abs(float(sb.mid()))), f"m={m} value drift")
    fig_dec = json.loads((HERE / "figures_data.json").read_text(encoding="utf-8"), parse_float=Decimal)
    sd_dec = {d["m"]: d for d in fig_dec["signed_derivatives"]}
    bmap = deriv_raw["inclusive_bounds_by_order"]
    for m in range(6, 16):
        lo_s, hi_s = bmap[str(m)]
        lo_d = Decimal(lo_s) / Decimal(10**6)
        hi_d = Decimal(hi_s) / Decimal(10**6)
        val_d = Decimal(sd_dec[m]["value"])
        require(lo_d <= val_d <= hi_d, f"m={m} outside derivatives.json enclosure ({val_d} not in [{lo_d}, {hi_d}])")
    margin = Q(receipt["certified_bound"])
    require(margin > 20853478613 and sd[15]["upper"] < -20853478613.0, "m=15 bound mismatch")
    checks.append("fig2a_all_15_signed_derivatives_verified")

    panels = fig_data["m15_panels"]
    require(len(panels) == 24, "expected 24 mirrored unit panels")
    running = 0.0
    for idx, p in enumerate(panels):
        require(p["k"] == idx and p["lo"] == idx and p["hi"] == idx + 1, "panel index mismatch")
        running += p["contrib"]
        require(abs(running - p["cumulative"]) < 1e3, "cumulative sum drift")
    flint.ctx.prec = 128
    D15 = se.ball(math.factorial(15) * (2 ** 15))
    for k_chk in (2, 6):
        c_true = float((-2 * D15 * se.integrate_cell(atoms, t0, 15, Q(k_chk), Q(k_chk + 1))).mid())
        require(abs(panels[k_chk]["contrib"] - c_true) <= 1e-6 * abs(c_true), f"panel k={k_chk} drift")
    require(-20853478613.03614 < fig_data["m15_finite_sum"] < -20853478613.03613, "m15 finite sum mismatch")
    checks.append("fig2b_24_mirrored_panels_and_cancellation_verified")

    compact_tex = re.sub(r"\s+", "", body)
    pos_atoms = [(a, wt) for a, wt in atoms if a > 0]
    a_nums = [int(a * 128) for a, _ in pos_atoms]
    b_nums = [int(wt * 16384) for _, wt in pos_atoms]
    require(a_nums == [129, 239, 367, 502, 608, 736, 899], "unexpected a_j numerators")
    require(b_nums == [3089, 2364, 821, 535, 203, 17, 3], "unexpected b_j numerators")
    require("a_j&" + "&".join(map(str, a_nums)) in compact_tex, "a_j row missing from main.tex")
    require("b_j&" + "&".join(map(str, b_nums)) in compact_tex, "b_j row missing from main.tex")
    require(r"Let$t_1=8191/16384$,$\nu=P_{t_1}\mu$and$s_0=1/16384$." in compact_tex, "times missing from main.tex")
    require(r"(-1)^{15}H_\nu^{(15)}(s_0)<-20\,853\,478\,613." in compact_tex, "theorem bound missing from main.tex")
    pdf_fp = PAPER / "paper.pdf" if (PAPER / "paper.pdf").is_file() else (PAPER / "main.pdf")
    rendered = subprocess.check_output(["pdftotext", "-layout", str(pdf_fp), "-"], encoding="utf-8")
    require("899" in rendered and "3089" in rendered and "853" in rendered, "rendered PDF table check failed")
    checks.append("tex_and_pdf_atom_table_and_parameters_verified")

    replay_out = subprocess.check_output(
        [sys.executable, "-B", str(encoder), "--verify-arb", cand["artifact"]],
        cwd=str(WORK),
        env={**os.environ, "ASTRA_ARB_PREC": str(cand["precision_bits"])},
        timeout=60,
        text=True,
    )
    require(json.loads(replay_out) == receipt, "fresh 256-bit Arb replay disagrees with receipt")
    checks.append("fresh_256bit_arb_replay_verified")

    print(json.dumps({"ok": True, "checks": checks, "figure_ids": figure_ids}))


if __name__ == "__main__":
    main()
