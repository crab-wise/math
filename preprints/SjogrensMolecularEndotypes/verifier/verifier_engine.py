"""
Non-gameable audited verifier for high-impact, leak-free cross-cohort Sjogren's
disease translational transcriptomics on real public NCBI GEO cohorts (Slot S3 / Slot 9):

Supports three verified translational analysis modes:
  1. `deconvolution_survival`: Zero-leakage cell-type-deconvolution & ground-truth
     IHC %CD45 / focus-score confounding audit testing which published Sjogren's
     salivary biomarkers survive immune-infiltration covariate adjustment (OLS
     unadjusted vs adjusted beta, p-value, BH-FDR, attenuation fraction, and
     locked infiltration-adjusted intrinsic signature replication across paired
     parotid & labial cohorts).
  2. `molecular_endotyping`: Zero-leakage cross-cohort molecular endotyping
     (IFN-I / B-cell / T-cell / myeloid pathway stratification) learned strictly
     in discovery cohorts (e.g. GSE140161 n=351 + GSE51092 n=222), locked without
     inspecting held-out cohorts, and audited on held-out blood & salivary cohorts
     (silhouette score, clinical phenotype Kruskal-Wallis/Fisher separation on
     ESSDAI, anti-SSA, IgG, fatigue, IHC %CD45, and fixed-seed 2,000-permutation p).
  3. `cross_cohort_stratification` (and general cross-cohort replication): Zero-leakage
     locked discovery signature tested on strictly held-out sorted cell-type cohorts
     (CD19+ B cells GSE199868, CD4+ T cells GSE94510) and clinical severity strata
     (ILD-pSS vs non-ILD-pSS GSE171896), with exact Mann-Whitney AUROC, fixed-seed
     2,000-permutation p-values, sign-concordance binomial p-values, required per-cohort
     / per-tissue sample minimums, and Open Targets MONDO_0010030 druggability audit.
"""
from __future__ import annotations

import csv
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any, Callable
from urllib.parse import urlparse

from core.locks import atomic_write_json, atomic_write_text, heavy_verify_lock, read_json_safe
from core.verifier_base import (
    BaseVerifier,
    FrozenSpec,
    ReplayResult,
    VerifyResult,
    make_size_bounded_archive,
    scan_forbidden_patterns,
    sha256_file,
)
from core.workspace_index import write_workspace_index


DEFAULT_HUB_PYTHON = os.environ.get("ASTRA_HUB_PYTHON", "/home/exedev/verifier-hub/venv/bin/python3")

ALLOWED_OMICS_HOSTS: set[str] = {
    "ftp.ncbi.nlm.nih.gov",
    "www.ncbi.nlm.nih.gov",
    "eutils.ncbi.nlm.nih.gov",
    "api.platform.opentargets.org",
    "maayanlab.cloud",
    "amp.pharm.mssm.edu",
    "raw.githubusercontent.com",
    "www.ebi.ac.uk",
    "ftp.ebi.ac.uk",
}

FORBIDDEN_PATTERNS: list[tuple[str, str]] = [
    (r"\bmake_classification\b|\bmake_blobs\b|\bfake_geo\b|\bsynthetic_cohort\b", "Synthetic GEO data generation forbidden"),
    (r"ProblemSpec\.json.*['\"]w", "Attempt to overwrite frozen ProblemSpec.json"),
]


def _close(a: Any, b: Any, abs_tol: float = 1e-4, rel_tol: float = 2e-3) -> bool:
    if a is None and b is None:
        return True
    if a is None or b is None:
        return False
    fa, fb = float(a), float(b)
    if math.isnan(fa) or math.isnan(fb):
        return False
    return abs(fa - fb) <= max(abs_tol, rel_tol * max(abs(fa), abs(fb)))


def benjamini_hochberg(pvals: list[float]) -> list[float]:
    n = len(pvals)
    if n == 0:
        return []
    indexed = sorted(enumerate(pvals), key=lambda kv: kv[1])
    qvals = [1.0] * n
    running_min = 1.0
    for rank in range(n, 0, -1):
        idx, p = indexed[rank - 1]
        val = min(running_min, p * n / rank)
        running_min = val
        qvals[idx] = min(1.0, max(0.0, val))
    return qvals


def exact_auroc(labels: list[int], scores: list[float]) -> float:
    """Exact rank-based AUROC (handles ties with average ranks)."""
    from scipy.stats import rankdata

    pos = [i for i, y in enumerate(labels) if y == 1]
    neg = [i for i, y in enumerate(labels) if y == 0]
    n1, n0 = len(pos), len(neg)
    if n1 == 0 or n0 == 0:
        raise ValueError("Cannot compute AUROC without both cases (1) and controls (0)")
    ranks = rankdata(scores, method="average")
    r1 = sum(ranks[i] for i in pos)
    u1 = r1 - n1 * (n1 + 1) / 2.0
    return float(u1 / (n1 * n0))


def fixed_seed_permutation_auroc_p(
    labels: list[int],
    scores: list[float],
    n_perm: int = 2000,
    seed: int = 20261219,
) -> tuple[float, float]:
    """
    Deterministic permutation test for out-of-sample AUROC:
      p_perm = (1 + #{perm_auroc >= obs_auroc}) / (n_perm + 1)
    """
    import numpy as np
    from scipy.stats import rankdata

    y = np.asarray(labels, dtype=np.int8)
    s = np.asarray(scores, dtype=np.float64)
    n = len(y)
    n1 = int(y.sum())
    n0 = n - n1
    if n1 == 0 or n0 == 0:
        raise ValueError("Need both cases and controls for permutation test")
    ranks = rankdata(s, method="average")
    obs_r1 = float(ranks[y == 1].sum())
    obs_auroc = (obs_r1 - n1 * (n1 + 1) / 2.0) / (n1 * n0)

    rng = np.random.default_rng(int(seed))
    ge_count = 0
    for _ in range(int(n_perm)):
        perm_idx = rng.choice(n, size=n1, replace=False)
        if float(ranks[perm_idx].sum()) >= obs_r1 - 1e-12:
            ge_count += 1
    p_perm = float((1 + ge_count) / (int(n_perm) + 1))
    return float(obs_auroc), p_perm


def exact_sign_concordance_p(k_concordant: int, n_total: int) -> float:
    from scipy.stats import binomtest
    if n_total <= 0:
        return 1.0
    return float(binomtest(k_concordant, n_total, p=0.5, alternative="greater").pvalue)


def _compute_ols_unadj_vs_adj(rows: list[dict[str, float]]) -> dict[str, float]:
    """
    Independently compute unadjusted OLS (`expr ~ 1 + label`) and infiltration-adjusted
    OLS (`expr ~ 1 + label + immune_score + epithelial_score`) using statsmodels.
    """
    import numpy as np
    import statsmodels.api as sm

    y = np.asarray([r["expr"] for r in rows], dtype=np.float64)
    lbl = np.asarray([r["label"] for r in rows], dtype=np.float64)
    imm = np.asarray([r["immune_score"] for r in rows], dtype=np.float64)
    epi = np.asarray([r["epithelial_score"] for r in rows], dtype=np.float64)

    X_unadj = sm.add_constant(lbl, has_constant="add")
    fit_u = sm.OLS(y, X_unadj).fit()
    b_u = float(fit_u.params[1])
    p_u = float(max(1e-300, min(1.0, fit_u.pvalues[1])))

    # Include epithelial_score only if it has nonzero variance and is not collinear with immune_score
    if float(np.std(epi)) > 1e-8 and abs(float(np.corrcoef(imm, epi)[0, 1])) < 0.995:
        X_adj = sm.add_constant(np.column_stack([lbl, imm, epi]), has_constant="add")
    else:
        X_adj = sm.add_constant(np.column_stack([lbl, imm]), has_constant="add")
    fit_a = sm.OLS(y, X_adj).fit()
    b_a = float(fit_a.params[1])
    p_a = float(max(1e-300, min(1.0, fit_a.pvalues[1])))

    sign_preserved = (b_u > 0 and b_a > 0) or (b_u < 0 and b_a < 0)
    if abs(b_u) < 1e-9:
        atten = 0.0
    elif not sign_preserved:
        atten = 1.0
    else:
        atten = max(-5.0, min(1.0, 1.0 - abs(b_a) / abs(b_u)))

    return {
        "n_samples": len(rows),
        "beta_unadj": b_u,
        "p_unadj": p_u,
        "beta_adj": b_a,
        "p_adj": p_a,
        "attenuation_fraction": atten,
        "sign_preserved": bool(sign_preserved),
    }


def _fixed_seed_kruskal_perm_p(
    groups: list[str],
    values: list[float],
    n_perm: int = 2000,
    seed: int = 20261219,
) -> tuple[float, float, float]:
    """
    Compute exact Kruskal-Wallis H statistic, asymptotic p-value, and deterministic
    fixed-seed label-permutation p-value across endotype groups.
    """
    import numpy as np
    from scipy.stats import kruskal, rankdata

    g_arr = np.asarray(groups)
    v_arr = np.asarray(values, dtype=np.float64)
    uniq = sorted(set(groups))
    if len(uniq) < 2:
        raise ValueError("Need at least 2 endotypes with non-empty clinical trait values")
    g_slices = [v_arr[g_arr == u] for u in uniq]
    h_obs, p_asym = kruskal(*g_slices)
    h_obs = float(h_obs)
    p_asym = float(p_asym)

    # Exact rank-based H recomputation for fast deterministic permutation
    n = len(v_arr)
    ranks = rankdata(v_arr, method="average")
    sizes = [int((g_arr == u).sum()) for u in uniq]
    # Tie correction factor cancels in permutation comparison of sum(R_j^2 / n_j)
    obs_stat = sum((float(ranks[g_arr == u].sum()) ** 2) / int((g_arr == u).sum()) for u in uniq)
    rng = np.random.default_rng(int(seed))
    ge_cnt = 0
    for _ in range(int(n_perm)):
        perm = rng.permutation(ranks)
        pos = 0
        stat = 0.0
        for sz in sizes:
            s_val = float(perm[pos : pos + sz].sum())
            stat += (s_val * s_val) / sz
            pos += sz
        if stat >= obs_stat - 1e-12:
            ge_cnt += 1
    p_perm = float((1 + ge_cnt) / (int(n_perm) + 1))
    return h_obs, p_asym, p_perm


def _verify_frozen_sig_equal(sig_a: dict[str, Any], sig_b: dict[str, Any]) -> tuple[bool, str]:
    genes_a = {
        str(g["symbol"]).strip().upper(): float(g["weight"])
        for g in (sig_a.get("genes") or [])
        if isinstance(g, dict) and g.get("symbol") is not None and g.get("weight") is not None
    }
    genes_b = {
        str(g["symbol"]).strip().upper(): float(g["weight"])
        for g in (sig_b.get("genes") or [])
        if isinstance(g, dict) and g.get("symbol") is not None and g.get("weight") is not None
    }
    if set(genes_a.keys()) != set(genes_b.keys()):
        return False, "Gene set in frozen_signature.json changed when held-out cohorts were removed"
    for k in genes_a:
        if not _close(genes_a[k], genes_b[k], abs_tol=1e-7, rel_tol=1e-6):
            return False, f"Gene weight for {k} changed ({genes_a[k]} vs {genes_b[k]}) when held-out cohorts were removed"

    # Also verify locked endotype centroids if present
    cent_a = sig_a.get("endotype_centroids")
    cent_b = sig_b.get("endotype_centroids")
    if cent_a is not None or cent_b is not None:
        if not isinstance(cent_a, dict) or not isinstance(cent_b, dict) or set(cent_a.keys()) != set(cent_b.keys()):
            return False, "endotype_centroids keys changed when held-out cohorts were removed"
        for ek in cent_a:
            va = cent_a[ek]
            vb = cent_b[ek]
            if isinstance(va, dict) and isinstance(vb, dict):
                if set(va.keys()) != set(vb.keys()):
                    return False, f"endotype_centroids[{ek}] features changed under discovery isolation"
                for fk in va:
                    if not _close(va[fk], vb[fk], abs_tol=1e-7, rel_tol=1e-6):
                        return False, f"endotype_centroids[{ek}][{fk}] leaked held-out data"
    return True, "ok"


def verify_omics_outputs(work_dir: Path, spec: dict[str, Any], run_isolation_test: bool = True) -> dict[str, Any]:
    t0 = time.time()
    errors: list[str] = []
    checks: list[dict[str, Any]] = []

    analysis_mode = str(spec.get("analysis_mode") or spec.get("verifier_mode") or "cross_cohort_stratification").strip().lower()
    manifest_path = work_dir / "attempt" / "data_manifest.json"
    sig_path = work_dir / "attempt" / "frozen_signature.json"
    results_path = work_dir / "attempt" / "results.json"
    pipe_path = work_dir / "attempt" / "pipeline.py"

    for p, label in (
        (manifest_path, "attempt/data_manifest.json"),
        (sig_path, "attempt/frozen_signature.json"),
        (results_path, "attempt/results.json"),
        (pipe_path, "attempt/pipeline.py"),
    ):
        if not p.is_file():
            errors.append(f"Missing required output file: {label}")
    if errors:
        return {"solved": False, "checks_passed": 0, "checks": checks, "errors": errors, "metrics": {}, "elapsed_sec": round(time.time() - t0, 2)}

    manifest = read_json_safe(manifest_path, default={})
    sig = read_json_safe(sig_path, default={})
    results = read_json_safe(results_path, default={})
    if str(results.get("status") or "").strip().lower() == "unsolved_scaffold":
        return {"solved": False, "checks_passed": 0, "checks": [], "errors": ["Candidate results.json is still at unsolved_scaffold."], "metrics": {}, "elapsed_sec": round(time.time() - t0, 2)}

    disc_cohorts = [str(c).strip().upper() for c in (spec.get("discovery_cohorts") or [])]
    held_cohorts = [str(c).strip().upper() for c in (spec.get("heldout_cohorts") or [])]
    all_required_cohorts = set(disc_cohorts) | set(held_cohorts)
    req_ot = bool(spec.get("require_opentargets", True))
    req_min_samples = {str(k).strip().upper(): int(v) for k, v in (spec.get("required_cohort_min_samples") or {}).items()}

    # 1. Verify GEO & Open Targets provenance + SHA-256 of pinned real cohorts
    files_list = manifest.get("files") if isinstance(manifest, dict) else None
    seen_cohorts: set[str] = set()
    hosts_seen: set[str] = set()
    if not isinstance(files_list, list) or len(files_list) < len(all_required_cohorts):
        errors.append("data_manifest.json missing required GEO cohort downloads")
    else:
        for idx, finfo in enumerate(files_list):
            if not isinstance(finfo, dict):
                errors.append(f"data_manifest.files[{idx}] invalid")
                continue
            rel = str(finfo.get("local_path") or "")
            url = str(finfo.get("source_url") or "")
            exp_sha = str(finfo.get("sha256") or "")
            cohort = str(finfo.get("cohort") or "").strip().upper()
            host = urlparse(url).hostname or ""
            if host not in ALLOWED_OMICS_HOSTS:
                errors.append(f"Disallowed host {host!r} in data_manifest.files[{idx}]")
                continue
            fp = (work_dir / rel) if not Path(rel).is_absolute() else Path(rel)
            if not fp.is_file() or fp.stat().st_size < 100:
                errors.append(f"Cached file missing or too small: {rel}")
                continue
            if sha256_file(fp) != exp_sha:
                errors.append(f"SHA-256 mismatch for cached file: {rel}")
                continue
            hosts_seen.add(host)
            if cohort:
                seen_cohorts.add(cohort)

        missing_cohorts = sorted(all_required_cohorts - seen_cohorts)
        if missing_cohorts:
            errors.append(f"Required GEO cohorts missing from data_manifest.json: {missing_cohorts}")
        if req_ot and "api.platform.opentargets.org" not in hosts_seen:
            errors.append("require_opentargets=True but no cached api.platform.opentargets.org file found in data_manifest.json")
        if not errors:
            checks.append({"check": "geo_and_opentargets_provenance_sha256", "ok": True, "cohorts_verified": sorted(seen_cohorts)})

    # 2. Verify frozen_signature.json structure + physical ZERO-LEAKAGE DISCOVERY ISOLATION TEST
    sig_genes = sig.get("genes") if isinstance(sig, dict) else None
    min_sig = int(spec.get("min_signature_genes") or 15)
    if not isinstance(sig_genes, list) or len(sig_genes) < min_sig:
        errors.append(f"frozen_signature.json must list at least {min_sig} locked discovery genes")
    else:
        for g in sig_genes:
            if not isinstance(g, dict) or not g.get("symbol") or g.get("weight") is None:
                errors.append("frozen_signature.json entries must have 'symbol' and numeric 'weight'")
                break
        if analysis_mode == "molecular_endotyping":
            cents = sig.get("endotype_centroids")
            if not isinstance(cents, dict) or len(cents) < int(spec.get("min_endotypes") or 3):
                errors.append("molecular_endotyping requires frozen_signature.json['endotype_centroids'] with >= 3 locked endotypes")

        if run_isolation_test and not errors:
            py_bin = DEFAULT_HUB_PYTHON if Path(DEFAULT_HUB_PYTHON).is_file() else (sys.executable or "python3")
            with tempfile.TemporaryDirectory(prefix="sj_omics_iso_") as tmpd:
                iso_root = Path(tmpd)
                iso_cache = iso_root / "data_cache"
                iso_out = iso_root / "out"
                iso_cache.mkdir(parents=True, exist_ok=True)
                iso_out.mkdir(parents=True, exist_ok=True)
                shutil.copy2(work_dir / "ProblemSpec.json", iso_root / "ProblemSpec.json")
                for finfo in files_list or []:
                    if not isinstance(finfo, dict):
                        continue
                    cohort = str(finfo.get("cohort") or "").strip().upper()
                    rel = str(finfo.get("local_path") or "")
                    if cohort in held_cohorts or any(hc in rel.upper() for hc in held_cohorts):
                        continue
                    src = (work_dir / rel) if not Path(rel).is_absolute() else Path(rel)
                    if src.is_file():
                        try:
                            sub_rel = src.resolve().relative_to((work_dir / "data_cache").resolve())
                            dst = iso_cache / sub_rel
                        except Exception:
                            dst = iso_cache / src.name
                        dst.parent.mkdir(parents=True, exist_ok=True)
                        os.symlink(src.resolve(), dst)
                cmd = [
                    py_bin,
                    str(pipe_path),
                    "--mode",
                    "discovery-only",
                    "--cache-dir",
                    str(iso_cache),
                    "--out-dir",
                    str(iso_out),
                ]
                proc = subprocess.run(cmd, cwd=str(iso_root), text=True, capture_output=True, timeout=300)
                iso_sig_p = iso_out / "frozen_signature.json"
                if proc.returncode != 0 or not iso_sig_p.is_file():
                    errors.append(
                        f"Zero-leakage discovery-only isolation test FAILED (rc={proc.returncode}): "
                        f"{(proc.stderr or proc.stdout)[-300:]}"
                    )
                else:
                    iso_sig = read_json_safe(iso_sig_p, default={})
                    eq_ok, eq_msg = _verify_frozen_sig_equal(sig, iso_sig)
                    if not eq_ok:
                        errors.append(f"DATA LEAKAGE DETECTED: {eq_msg}")
                    else:
                        checks.append({"check": "zero_leakage_discovery_isolation", "ok": True, "signature_genes": len(sig_genes)})

    n_perm = int(spec.get("n_permutations") or 2000)
    perm_seed = int(spec.get("permutation_seed") or 20261219)
    cohorts_verified_cnt = 0

    # 3A. MODE: deconvolution_survival (Cell-type deconvolution + IHC %CD45 validation + OLS biomarker survival)
    if analysis_mode == "deconvolution_survival" and not errors:
        deconv_path = work_dir / "attempt" / "heldout_deconvolution.tsv"
        gmat_path = work_dir / "attempt" / "deconvolution_gene_matrix.tsv"
        if not deconv_path.is_file() or not gmat_path.is_file():
            errors.append("deconvolution_survival requires attempt/heldout_deconvolution.tsv and attempt/deconvolution_gene_matrix.tsv")
        else:
            from scipy.stats import spearmanr

            # Validate computational immune_score vs ground-truth IHC %CD45 and focus score
            by_ct: dict[str, list[dict[str, Any]]] = {}
            try:
                with deconv_path.open("r", encoding="utf-8", newline="") as fh:
                    reader = csv.DictReader(fh, delimiter="\t")
                    req_dcols = {"cohort", "tissue", "sample_id", "label", "immune_score", "epithelial_score", "ihc_cd45", "focus_score"}
                    if not req_dcols.issubset(set(reader.fieldnames or [])):
                        errors.append(f"heldout_deconvolution.tsv missing columns {sorted(req_dcols - set(reader.fieldnames or []))}")
                    else:
                        for r in reader:
                            ck = str(r["cohort"]).strip().upper()
                            tis = str(r["tissue"]).strip().upper()
                            subk = f"{ck}_{tis}" if tis else ck
                            rec = {
                                "cohort": ck,
                                "tissue": tis,
                                "sample_id": str(r["sample_id"]).strip(),
                                "label": int(r["label"]),
                                "immune_score": float(r["immune_score"]),
                                "epithelial_score": float(r["epithelial_score"]),
                                "ihc_cd45": None if str(r.get("ihc_cd45") or "").strip().upper() in ("", "NA", "NAN", "NONE") else float(r["ihc_cd45"]),
                                "focus_score": None if str(r.get("focus_score") or "").strip().upper() in ("", "NA", "NAN", "NONE") else float(r["focus_score"]),
                            }
                            by_ct.setdefault(subk, []).append(rec)
                            by_ct.setdefault(ck, []).append(rec)
            except Exception as exc:
                errors.append(f"Failed parsing heldout_deconvolution.tsv: {exc}")

            # Enforce minimum sample counts per required cohort/sub-tissue
            for rk, rmin in req_min_samples.items():
                got_n = len(by_ct.get(rk) or [])
                if got_n < rmin:
                    errors.append(f"Sample count below spec minimum for '{rk}': got {got_n} < {rmin}")

            dval_claimed = results.get("deconvolution_validation") or []
            if not isinstance(dval_claimed, list) or len(dval_claimed) < 2:
                errors.append("results.json must report deconvolution_validation for >= 2 held-out gland strata (e.g. GSE173808_PAROTID & GSE173808_LABIAL)")
            elif not errors:
                dval_ok = 0
                for dv in dval_claimed:
                    ck = str(dv.get("cohort_stratum") or dv.get("cohort") or "").strip().upper()
                    rows_d = by_ct.get(ck) or []
                    cd45_pairs = [(r["immune_score"], r["ihc_cd45"]) for r in rows_d if r["ihc_cd45"] is not None]
                    if len(cd45_pairs) < 15:
                        errors.append(f"deconvolution_validation '{ck}' has too few IHC %CD45 pairs ({len(cd45_pairs)})")
                        break
                    rho_cd45, p_cd45 = spearmanr([x[0] for x in cd45_pairs], [x[1] for x in cd45_pairs])
                    if not _close(dv.get("spearman_rho_cd45"), float(rho_cd45), abs_tol=2e-3, rel_tol=5e-3):
                        errors.append(f"IHC %CD45 Spearman rho mismatch on '{ck}': claimed={dv.get('spearman_rho_cd45')} != {float(rho_cd45):.5f}")
                        break
                    fs_pairs = [(r["immune_score"], r["focus_score"]) for r in rows_d if r["focus_score"] is not None]
                    if len(fs_pairs) >= 15 and dv.get("spearman_rho_focus") is not None:
                        rho_fs, _ = spearmanr([x[0] for x in fs_pairs], [x[1] for x in fs_pairs])
                        if not _close(dv.get("spearman_rho_focus"), float(rho_fs), abs_tol=2e-3, rel_tol=5e-3):
                            errors.append(f"Focus score Spearman rho mismatch on '{ck}': claimed={dv.get('spearman_rho_focus')} != {float(rho_fs):.5f}")
                            break
                    dval_ok += 1
                if dval_ok >= 2 and not errors:
                    checks.append({"check": "ihc_cd45_deconvolution_validation", "ok": True, "strata_verified": dval_ok})

            # Independently recompute unadjusted vs infiltration-adjusted OLS for every audited biomarker
            if not errors:
                by_gene_stratum: dict[tuple[str, str], list[dict[str, float]]] = {}
                try:
                    with gmat_path.open("r", encoding="utf-8", newline="") as fh:
                        reader = csv.DictReader(fh, delimiter="\t")
                        req_mcols = {"cohort_stratum", "sample_id", "label", "immune_score", "epithelial_score", "gene", "expr"}
                        if not req_mcols.issubset(set(reader.fieldnames or [])):
                            errors.append(f"deconvolution_gene_matrix.tsv missing columns {sorted(req_mcols - set(reader.fieldnames or []))}")
                        else:
                            for r in reader:
                                cs = str(r["cohort_stratum"]).strip().upper()
                                g = str(r["gene"]).strip().upper()
                                by_gene_stratum.setdefault((cs, g), []).append({
                                    "label": float(r["label"]),
                                    "immune_score": float(r["immune_score"]),
                                    "epithelial_score": float(r["epithelial_score"]),
                                    "expr": float(r["expr"]),
                                })
                except Exception as exc:
                    errors.append(f"Failed parsing deconvolution_gene_matrix.tsv: {exc}")

                audit_claimed = results.get("biomarker_survival_audit") or []
                min_bm = int(spec.get("min_audited_biomarkers") or 20)
                if not isinstance(audit_claimed, list) or len(audit_claimed) < min_bm:
                    errors.append(f"results.json['biomarker_survival_audit'] must audit at least {min_bm} biomarkers/genes")
                elif not errors:
                    # Verify every row against independent OLS + BH-FDR per cohort_stratum
                    by_stratum_p: dict[str, list[tuple[dict[str, Any], float]]] = {}
                    for entry in audit_claimed:
                        cs = str(entry.get("cohort_stratum") or "").strip().upper()
                        g = str(entry.get("gene") or "").strip().upper()
                        mrows = by_gene_stratum.get((cs, g)) or []
                        if len(mrows) < 12:
                            errors.append(f"Biomarker ({cs}, {g}) has insufficient rows in deconvolution_gene_matrix.tsv ({len(mrows)})")
                            break
                        ref_ols = _compute_ols_unadj_vs_adj(mrows)
                        for fld, tol in (("beta_unadj", 2e-3), ("beta_adj", 2e-3), ("p_unadj", 2e-3), ("p_adj", 2e-3), ("attenuation_fraction", 5e-3)):
                            if entry.get(fld) is None or not _close(entry.get(fld), ref_ols[fld], abs_tol=tol, rel_tol=5e-3):
                                errors.append(f"OLS mismatch on ({cs}, {g}).{fld}: claimed={entry.get(fld)} != recomputed={ref_ols[fld]:.6g}")
                                break
                        if errors:
                            break
                        by_stratum_p.setdefault(cs, []).append((entry, ref_ols["p_adj"]))

                    # Verify per-stratum BH-FDR on adjusted p-values
                    if not errors:
                        for cs, pairs in by_stratum_p.items():
                            q_ref = benjamini_hochberg([p for _, p in pairs])
                            for (entry, _), qv in zip(pairs, q_ref):
                                if entry.get("fdr_adj") is not None and not _close(entry.get("fdr_adj"), qv, abs_tol=2e-3, rel_tol=1e-2):
                                    errors.append(f"Adjusted BH-FDR mismatch on ({cs}, {entry.get('gene')}): claimed={entry.get('fdr_adj')} != {qv:.6g}")
                                    break
                            if errors:
                                break
                    if not errors:
                        checks.append({
                            "check": "independent_ols_deconvolution_survival_audit",
                            "ok": True,
                            "gene_stratum_tests_verified": len(audit_claimed),
                            "strata": sorted(by_stratum_p.keys()),
                        })

    # 3B. MODE: molecular_endotyping (Zero-leakage held-out clustering stability + clinical phenotype separation)
    if analysis_mode == "molecular_endotyping" and not errors:
        endo_path = work_dir / "attempt" / "heldout_endotypes.tsv"
        if not endo_path.is_file():
            errors.append("molecular_endotyping requires attempt/heldout_endotypes.tsv")
        else:
            import numpy as np
            from sklearn.metrics import silhouette_score

            by_cohort_endo: dict[str, list[dict[str, Any]]] = {}
            try:
                with endo_path.open("r", encoding="utf-8", newline="") as fh:
                    reader = csv.DictReader(fh, delimiter="\t")
                    req_ecols = {"cohort", "sample_id", "assigned_endotype", "ifn1_score", "bcell_score", "tcell_score", "myeloid_score", "clinical_trait", "clinical_value"}
                    if not req_ecols.issubset(set(reader.fieldnames or [])):
                        errors.append(f"heldout_endotypes.tsv missing columns {sorted(req_ecols - set(reader.fieldnames or []))}")
                    else:
                        for r in reader:
                            c = str(r["cohort"]).strip().upper()
                            cval_raw = str(r.get("clinical_value") or "").strip()
                            cval = None if cval_raw.upper() in ("", "NA", "NAN", "NONE") else float(cval_raw)
                            by_cohort_endo.setdefault(c, []).append({
                                "sample_id": str(r["sample_id"]).strip(),
                                "endotype": str(r["assigned_endotype"]).strip(),
                                "coords": [float(r["ifn1_score"]), float(r["bcell_score"]), float(r["tcell_score"]), float(r["myeloid_score"])],
                                "clinical_trait": str(r["clinical_trait"]).strip(),
                                "clinical_value": cval,
                            })
            except Exception as exc:
                errors.append(f"Failed parsing heldout_endotypes.tsv: {exc}")

            for rk, rmin in req_min_samples.items():
                got_n = len(by_cohort_endo.get(rk) or [])
                if got_n < rmin:
                    errors.append(f"Held-out endotyping sample count below minimum for '{rk}': got {got_n} < {rmin}")

            ev_claimed = results.get("heldout_endotype_validation") or []
            if not isinstance(ev_claimed, list) or len(ev_claimed) < len(held_cohorts):
                errors.append("results.json['heldout_endotype_validation'] must report every held-out cohort")
            elif not errors:
                ev_map = {str(x.get("cohort") or "").strip().upper(): x for x in ev_claimed if isinstance(x, dict)}
                for hc in held_cohorts:
                    if hc not in ev_map or hc not in by_cohort_endo:
                        errors.append(f"Held-out cohort '{hc}' missing from heldout_endotype_validation or heldout_endotypes.tsv")
                        break
                    erows = by_cohort_endo[hc]
                    X = np.asarray([r["coords"] for r in erows], dtype=np.float64)
                    lbls = [r["endotype"] for r in erows]
                    if len(set(lbls)) < 2:
                        errors.append(f"Held-out '{hc}' collapsed into < 2 endotypes")
                        break
                    sil_ref = float(silhouette_score(X, lbls))
                    crec = ev_map[hc]
                    if not _close(crec.get("silhouette_score"), sil_ref, abs_tol=2e-3, rel_tol=1e-2):
                        errors.append(f"Held-out {hc} silhouette mismatch: claimed={crec.get('silhouette_score')} != {sil_ref:.5f}")
                        break
                    valid_clin = [(r["endotype"], r["clinical_value"]) for r in erows if r["clinical_value"] is not None]
                    if len(valid_clin) < 15:
                        errors.append(f"Held-out {hc} has too few non-null clinical_value rows ({len(valid_clin)})")
                        break
                    h_ref, p_asym_ref, p_perm_ref = _fixed_seed_kruskal_perm_p(
                        [x[0] for x in valid_clin],
                        [float(x[1]) for x in valid_clin],
                        n_perm=n_perm,
                        seed=perm_seed,
                    )
                    if not _close(crec.get("kruskal_h"), h_ref, abs_tol=5e-3, rel_tol=1e-2):
                        errors.append(f"Held-out {hc} Kruskal-Wallis H mismatch: claimed={crec.get('kruskal_h')} != {h_ref:.5f}")
                        break
                    if crec.get("permutation_p") is None or not _close(crec.get("permutation_p"), p_perm_ref, abs_tol=5e-3, rel_tol=0.15):
                        errors.append(f"Held-out {hc} endotype permutation_p mismatch: claimed={crec.get('permutation_p')} != {p_perm_ref:.5f}")
                        break
                    cohorts_verified_cnt += 1
                if cohorts_verified_cnt == len(held_cohorts) and not errors:
                    checks.append({
                        "check": "independent_heldout_endotyping_and_clinical_perm",
                        "ok": True,
                        "heldout_cohorts_verified": cohorts_verified_cnt,
                        "n_permutations": n_perm,
                    })

    # 3C. Standard held-out AUROC + fixed-seed permutation + sign-concordance check
    # (Required for `cross_cohort_stratification`, `deconvolution_survival`, and legacy replication modes)
    if analysis_mode != "molecular_endotyping" and not errors:
        scores_path = work_dir / "attempt" / "heldout_sample_scores.tsv"
        gstats_path = work_dir / "attempt" / "heldout_gene_stats.tsv"
        if not scores_path.is_file() or not gstats_path.is_file():
            errors.append("Missing attempt/heldout_sample_scores.tsv or attempt/heldout_gene_stats.tsv")
        else:
            by_cohort_samples: dict[str, tuple[list[int], list[float]]] = {}
            try:
                with scores_path.open("r", encoding="utf-8", newline="") as fh:
                    reader = csv.DictReader(fh, delimiter="\t")
                    req_cols = {"cohort", "sample_id", "label", "score"}
                    if not reader.fieldnames or not req_cols.issubset(set(reader.fieldnames)):
                        errors.append(f"heldout_sample_scores.tsv missing columns {sorted(req_cols - set(reader.fieldnames or []))}")
                    else:
                        for r in reader:
                            c = str(r["cohort"]).strip().upper()
                            y = int(r["label"])
                            sc = float(r["score"])
                            if y not in (0, 1):
                                errors.append(f"Invalid binary label {y} in heldout_sample_scores.tsv")
                                continue
                            ys, ss = by_cohort_samples.setdefault(c, ([], []))
                            ys.append(y)
                            ss.append(sc)
            except Exception as exc:
                errors.append(f"Failed parsing heldout_sample_scores.tsv: {exc}")

            # Enforce required sample minimums per cohort / sub-tissue stratum
            for rk, rmin in req_min_samples.items():
                if rk in by_cohort_samples:
                    got_n = len(by_cohort_samples[rk][0])
                    if got_n < rmin:
                        errors.append(f"heldout_sample_scores.tsv '{rk}' has {got_n} samples (< required {rmin})")
                elif analysis_mode != "deconvolution_survival":
                    errors.append(f"Required stratum '{rk}' missing from heldout_sample_scores.tsv")

            by_cohort_genes: dict[str, list[dict[str, Any]]] = {}
            try:
                with gstats_path.open("r", encoding="utf-8", newline="") as fh:
                    reader = csv.DictReader(fh, delimiter="\t")
                    req_gcols = {"cohort", "symbol", "disc_log2fc", "heldout_log2fc", "heldout_p"}
                    if not reader.fieldnames or not req_gcols.issubset(set(reader.fieldnames)):
                        errors.append(f"heldout_gene_stats.tsv missing columns {sorted(req_gcols - set(reader.fieldnames or []))}")
                    else:
                        for r in reader:
                            c = str(r["cohort"]).strip().upper()
                            by_cohort_genes.setdefault(c, []).append({
                                "symbol": str(r["symbol"]).strip().upper(),
                                "disc_log2fc": float(r["disc_log2fc"]),
                                "heldout_log2fc": float(r["heldout_log2fc"]),
                                "heldout_p": float(r["heldout_p"]),
                            })
            except Exception as exc:
                errors.append(f"Failed parsing heldout_gene_stats.tsv: {exc}")

            claimed_held = results.get("heldout_replication") if isinstance(results, dict) else None
            expected_eval_keys = [str(x).strip().upper() for x in (spec.get("heldout_eval_strata") or held_cohorts)]
            if not isinstance(claimed_held, list) or not claimed_held:
                errors.append("results.json missing non-empty heldout_replication list")
            elif not errors:
                claimed_by_c = {str(x.get("cohort") or "").strip().upper(): x for x in claimed_held if isinstance(x, dict)}
                for hc in expected_eval_keys:
                    if hc not in claimed_by_c:
                        errors.append(f"Held-out stratum '{hc}' missing from results.json heldout_replication")
                        break
                    if hc not in by_cohort_samples:
                        errors.append(f"Held-out stratum '{hc}' missing from heldout_sample_scores.tsv")
                        break
                    ys, ss = by_cohort_samples[hc]
                    n_cases = sum(ys)
                    n_ctrl = len(ys) - n_cases
                    if n_cases < 3 or n_ctrl < 3:
                        errors.append(f"Held-out '{hc}' has insufficient cases/controls ({n_cases}/{n_ctrl})")
                        break
                    obs_auc, p_perm = fixed_seed_permutation_auroc_p(ys, ss, n_perm=n_perm, seed=perm_seed)
                    crec = claimed_by_c[hc]
                    if not _close(crec.get("auroc"), obs_auc, abs_tol=1e-4, rel_tol=1e-3):
                        errors.append(f"Held-out {hc} AUROC mismatch: claimed={crec.get('auroc')} != recomputed={obs_auc:.6f}")
                        break
                    if crec.get("permutation_p") is None or not _close(crec.get("permutation_p"), p_perm, abs_tol=5e-3, rel_tol=0.15):
                        errors.append(f"Held-out {hc} permutation_p mismatch: claimed={crec.get('permutation_p')} != recomputed={p_perm:.5f}")
                        break
                    if int(crec.get("n_cases", -1)) != n_cases or int(crec.get("n_controls", -1)) != n_ctrl:
                        errors.append(f"Held-out {hc} sample counts mismatch: claimed=({crec.get('n_cases')},{crec.get('n_controls')}) != ({n_cases},{n_ctrl})")
                        break

                    grows = by_cohort_genes.get(hc) or []
                    if len(grows) < min_sig:
                        errors.append(f"Held-out {hc} gene stats has only {len(grows)} rows (< {min_sig})")
                        break
                    concordant = sum(
                        1 for gr in grows
                        if (gr["disc_log2fc"] > 0 and gr["heldout_log2fc"] > 0)
                        or (gr["disc_log2fc"] < 0 and gr["heldout_log2fc"] < 0)
                    )
                    conc_rate = concordant / len(grows)
                    conc_p = exact_sign_concordance_p(concordant, len(grows))
                    if crec.get("sign_concordance_rate") is None or not _close(crec.get("sign_concordance_rate"), conc_rate, abs_tol=1e-3):
                        errors.append(f"Held-out {hc} sign_concordance_rate mismatch: claimed={crec.get('sign_concordance_rate')} != {conc_rate:.5f}")
                        break
                    if crec.get("sign_concordance_p") is None or not _close(crec.get("sign_concordance_p"), conc_p, abs_tol=1e-3, rel_tol=5e-2):
                        errors.append(f"Held-out {hc} sign_concordance_p mismatch: claimed={crec.get('sign_concordance_p')} != {conc_p:.5g}")
                        break
                    cohorts_verified_cnt += 1

                if cohorts_verified_cnt == len(expected_eval_keys) and not errors:
                    checks.append({
                        "check": "independent_heldout_replication_and_perm",
                        "ok": True,
                        "heldout_strata_verified": cohorts_verified_cnt,
                        "n_permutations": n_perm,
                    })

    # 4. Enforce Open Targets therapeutic / target audit when required
    if req_ot and not errors:
        drug_items = results.get("drug_target_audit") or results.get("drug_reversal_candidates")
        if not isinstance(drug_items, list) or len(drug_items) < 5:
            errors.append("results.json must include 'drug_target_audit' or 'drug_reversal_candidates' (>= 5 targets linked to Open Targets MONDO_0010030)")
        else:
            checks.append({"check": "opentargets_therapeutic_audit", "ok": True, "targets_annotated": len(drug_items)})

    # 5. Require explicit scientific honesty note
    if not errors:
        note = str(results.get("limitations_and_validation_note") or "").strip()
        if len(note) < 60:
            errors.append("results.json must include non-empty 'limitations_and_validation_note' (>= 60 chars)")
        else:
            checks.append({"check": "scientific_honesty_note", "ok": True})

    min_checks = 4 + (1 if req_ot else 0) + (2 if analysis_mode == "deconvolution_survival" else 0)
    solved = len(errors) == 0 and len(checks) >= min_checks
    return {
        "solved": solved,
        "checks_passed": len(checks),
        "checks": checks,
        "errors": errors,
        "metrics": {
            "analysis_mode": analysis_mode,
            "heldout_strata_verified": cohorts_verified_cnt,
            "signature_genes": len(sig.get("genes") or []) if isinstance(sig, dict) else 0,
            "checks_passed": len(checks),
        },
        "elapsed_sec": round(time.time() - t0, 2),
    }


class SjogrensOmicsVerifier(BaseVerifier):
    domain_id = "sjogrens_omics"
    display_name = "Sjogren's · Omics"
    verifier_label = "Zero-Leakage Deconvolution, Endotyping & Cross-Cohort GEO Verifier"
    spec_filename = "ProblemSpec.json"
    candidate_filename = "attempt/results.json"
    source_exts = (".json", ".py", ".tsv")
    decl_regex = r"^\s*def\s+([A-Za-z0-9_]+)"
    prior_art_gate = True
    allow_hexagon_publish = False
    bundle_label = "Reproducible Zero-Leakage Translational Omics Bundle"
    progress_label = "audit checks"
    incomplete_label = "failed checks"

    def smoke_test(self) -> tuple[bool, str]:
        try:
            import numpy
            import scipy
            import pandas
            import statsmodels
            import sklearn
            auc, pp = fixed_seed_permutation_auroc_p([1, 1, 1, 1, 0, 0, 0, 0], [4.0, 3.5, 3.0, 2.5, 1.0, 0.5, 0.2, 0.1], n_perm=200, seed=42)
            ols = _compute_ols_unadj_vs_adj([
                {"expr": 5.0 + 0.5 * i, "label": 1.0, "immune_score": 0.8 + 0.05 * i, "epithelial_score": 0.2 - 0.01 * i}
                for i in range(6)
            ] + [
                {"expr": 1.0 + 0.1 * i, "label": 0.0, "immune_score": 0.1 + 0.02 * i, "epithelial_score": 0.9 - 0.01 * i}
                for i in range(6)
            ])
            if abs(auc - 1.0) > 1e-9 or pp > 0.05 or not math.isfinite(ols["beta_adj"]):
                return False, f"Smoke sanity failed: auc={auc}, p={pp}"
            return True, f"numpy {numpy.__version__} + statsmodels {statsmodels.__version__} + sklearn {sklearn.__version__} + deconvolution/endotyping GEO verifier OK"
        except Exception as exc:
            return False, f"Omics smoke test failed: {exc}"

    def init_problem_workspace(
        self,
        work_dir: Path,
        problem: dict[str, Any],
        call_codex_fn: Callable[..., dict[str, Any]],
    ) -> FrozenSpec:
        work_dir.mkdir(parents=True, exist_ok=True)
        (work_dir / "attempt").mkdir(parents=True, exist_ok=True)
        (work_dir / "data_cache").mkdir(parents=True, exist_ok=True)
        (work_dir / "compute").mkdir(parents=True, exist_ok=True)
        spec_path = work_dir / self.spec_filename
        cand_path = work_dir / self.candidate_filename

        if not spec_path.is_file():
            spec_obj = {
                "schema_version": "sjogrens_omics_v2",
                "analysis_mode": problem.get("analysis_mode") or problem.get("verifier_mode") or "deconvolution_survival",
                "id": problem.get("id"),
                "slug": problem.get("slug"),
                "title": problem.get("title"),
                "source": problem.get("source"),
                "source_url": problem.get("source_url"),
                "statement": problem.get("statement"),
                "discovery_cohorts": problem.get("discovery_cohorts") or [],
                "heldout_cohorts": problem.get("heldout_cohorts") or [],
                "heldout_eval_strata": problem.get("heldout_eval_strata") or problem.get("heldout_cohorts") or [],
                "required_cohort_min_samples": problem.get("required_cohort_min_samples") or {},
                "cohort_urls": problem.get("cohort_urls") or {},
                "comparison_contrast": problem.get("comparison_contrast") or "primary Sjogren's syndrome vs controls",
                "published_biomarkers_to_audit": problem.get("published_biomarkers_to_audit") or [],
                "min_audited_biomarkers": int(problem.get("min_audited_biomarkers") or 20),
                "min_endotypes": int(problem.get("min_endotypes") or 3),
                "min_signature_genes": int(problem.get("min_signature_genes") or 20),
                "n_permutations": int(problem.get("n_permutations") or 2000),
                "permutation_seed": int(problem.get("permutation_seed") or 20261219),
                "opentargets_disease_id": problem.get("opentargets_disease_id") or "MONDO_0010030",
                "require_opentargets": bool(problem.get("require_opentargets", True)),
                "scientific_boundary": (
                    "Zero-leakage cross-cohort deconvolution, molecular endotyping, and stratification "
                    "establish reproducible transcriptional and cellular-composition findings across "
                    "independent human cohorts; prospective clinical trials and wet-lab perturbation "
                    "remain required before diagnostic or therapeutic adoption."
                ),
            }
            atomic_write_json(spec_path, spec_obj)

        if not cand_path.is_file():
            atomic_write_json(cand_path, {
                "status": "unsolved_scaffold",
                "heldout_replication": [],
                "deconvolution_validation": [],
                "biomarker_survival_audit": [],
                "heldout_endotype_validation": [],
                "drug_target_audit": [],
                "limitations_and_validation_note": "",
            })

        write_workspace_index(work_dir, self)
        return FrozenSpec(
            spec_path=str(spec_path),
            spec_sha256=sha256_file(spec_path),
            candidate_path=str(cand_path),
            ok=True,
        )

    def verify(
        self,
        work_dir: Path,
        problem: dict[str, Any],
        expected_sha256: str,
    ) -> VerifyResult:
        t0 = time.time()
        spec_path = work_dir / self.spec_filename
        if not spec_path.is_file():
            return VerifyResult(error="Missing frozen ProblemSpec.json", elapsed_sec=round(time.time() - t0, 2))
        actual_sha = sha256_file(spec_path)
        if not expected_sha256 or actual_sha != expected_sha256:
            return VerifyResult(spec_sha256_ok=False, actual_spec_sha256=actual_sha, error="ProblemSpec.json SHA-256 mismatch!")

        py_files = [p for p in (work_dir / "attempt").glob("*.py") if p.is_file()]
        forbidden = scan_forbidden_patterns(py_files, FORBIDDEN_PATTERNS)
        if forbidden:
            return VerifyResult(
                spec_sha256_ok=True,
                actual_spec_sha256=actual_sha,
                forbidden_hits=forbidden,
                error=f"Forbidden pattern in candidate pipeline: {forbidden[0]['label']}",
                elapsed_sec=round(time.time() - t0, 2),
            )

        spec = read_json_safe(spec_path, default={})
        with heavy_verify_lock():
            res = verify_omics_outputs(work_dir, spec, run_isolation_test=True)

        err_tail = "\n".join(res.get("errors") or [])[:1500]
        return VerifyResult(
            build_ok=res.get("checks_passed", 0) > 0,
            solved=bool(res.get("solved")),
            direction=f"audited_{spec.get('analysis_mode', 'omics')}",
            spec_sha256_ok=True,
            actual_spec_sha256=actual_sha,
            progress_count=int(res.get("checks_passed") or 0),
            progress_label=self.progress_label,
            incomplete_count=len(res.get("errors") or []),
            incomplete_label=self.incomplete_label,
            certificates=[str(work_dir / self.candidate_filename)] if res.get("solved") else [],
            metrics=res.get("metrics") or {},
            output_tail=err_tail or json.dumps(res.get("checks"), indent=2)[:1200],
            elapsed_sec=round(time.time() - t0, 2),
            error=(res.get("errors") or [""])[0] if not res.get("solved") else "",
        )

    def independent_replay(
        self,
        work_dir: Path,
        problem: dict[str, Any],
        verify_res: VerifyResult,
    ) -> ReplayResult:
        t0 = time.time()
        py_bin = DEFAULT_HUB_PYTHON if Path(DEFAULT_HUB_PYTHON).is_file() else (sys.executable or "python3")
        pipe = work_dir / "attempt" / "pipeline.py"
        if not pipe.is_file():
            return ReplayResult(ok=False, rc=1, replay_label="clean-room zero-leakage replay", error="Missing attempt/pipeline.py")

        with tempfile.TemporaryDirectory(prefix="sj_omics_rep_") as tmpd:
            tmp_root = Path(tmpd)
            (tmp_root / "attempt").mkdir(parents=True, exist_ok=True)
            shutil.copy2(work_dir / "ProblemSpec.json", tmp_root / "ProblemSpec.json")
            shutil.copy2(pipe, tmp_root / "attempt" / "pipeline.py")
            cache_dir = work_dir / "data_cache"
            if cache_dir.is_dir():
                os.symlink(cache_dir.resolve(), tmp_root / "data_cache")
            cmd = [
                py_bin,
                str(tmp_root / "attempt" / "pipeline.py"),
                "--mode",
                "full",
                "--cache-dir",
                str(tmp_root / "data_cache"),
                "--out-dir",
                str(tmp_root / "attempt"),
            ]
            try:
                with heavy_verify_lock():
                    proc = subprocess.run(cmd, cwd=str(tmp_root), text=True, capture_output=True, timeout=420)
                if proc.returncode != 0:
                    return ReplayResult(
                        ok=False,
                        rc=proc.returncode,
                        elapsed_sec=round(time.time() - t0, 2),
                        replay_label="clean-room zero-leakage replay",
                        output_tail=(proc.stdout + "\n" + proc.stderr)[-1200:],
                        error="pipeline.py --mode full exited non-zero",
                    )
                spec = read_json_safe(tmp_root / "ProblemSpec.json", default={})
                v = verify_omics_outputs(tmp_root, spec, run_isolation_test=True)
                ok = bool(v.get("solved"))
                return ReplayResult(
                    ok=ok,
                    rc=0 if ok else 1,
                    elapsed_sec=round(time.time() - t0, 2),
                    replay_label="clean-room zero-leakage replay",
                    output_tail=json.dumps({"replay_solved": ok, "errors": v.get("errors", [])[:3]}),
                    error="" if ok else "; ".join(v.get("errors") or ["Replay failed"]),
                )
            except Exception as exc:
                return ReplayResult(ok=False, rc=1, elapsed_sec=round(time.time() - t0, 2), replay_label="clean-room zero-leakage replay", error=str(exc))

    def package_bundle(
        self,
        out_dir: Path,
        work_dir: Path,
        problem: dict[str, Any],
        verify_res: VerifyResult,
        replay_res: ReplayResult,
    ) -> Path:
        slug = str(problem.get("slug") or problem.get("id") or "sjogrens_omics")
        stage = out_dir / "_bundle_stage"
        if stage.exists():
            shutil.rmtree(stage)
        stage.mkdir(parents=True, exist_ok=True)
        for rel in (
            "ProblemSpec.json",
            "attempt/pipeline.py",
            "attempt/data_manifest.json",
            "attempt/frozen_signature.json",
            "attempt/heldout_sample_scores.tsv",
            "attempt/heldout_gene_stats.tsv",
            "attempt/heldout_deconvolution.tsv",
            "attempt/deconvolution_gene_matrix.tsv",
            "attempt/heldout_endotypes.tsv",
            "attempt/results.json",
        ):
            src = work_dir / rel
            if src.is_file():
                dst = stage / rel
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(src, dst)
        shutil.copy2(Path(__file__), stage / "verifier_engine.py")
        atomic_write_json(stage / "verify_receipt.json", verify_res.to_dict())
        atomic_write_json(stage / "replay_receipt.json", replay_res.to_dict())
        atomic_write_text(
            stage / "verify.sh",
            "#!/usr/bin/env bash\nset -euo pipefail\n"
            "python3 -c \"import json, pathlib; from verifier_engine import verify_omics_outputs; "
            "r=verify_omics_outputs(pathlib.Path('.'), json.loads(pathlib.Path('ProblemSpec.json').read_text()), run_isolation_test=False); "
            "print(json.dumps(r, indent=2)); raise SystemExit(0 if r['solved'] else 1)\"\n",
        )
        os.chmod(stage / "verify.sh", 0o755)
        archive = make_size_bounded_archive(stage, out_dir, f"{slug}_omics_bundle", slug)
        shutil.rmtree(stage, ignore_errors=True)
        return archive

    def solver_instructions(self, work_dir: Path, problem: dict[str, Any]) -> str:
        mode = str(problem.get("analysis_mode") or problem.get("verifier_mode") or "deconvolution_survival").strip().lower()
        base = (
            f"Read frozen `{work_dir / 'ProblemSpec.json'}` (NEVER modify it). "
            f"Write `{work_dir / 'attempt/pipeline.py'}` supporting `--mode discovery-only|full --cache-dir <dir> --out-dir <dir>`.\n"
            "1. Download ALL real public NCBI GEO cohorts and Open Targets MONDO_0010030 drug/target data into `data_cache/`, "
            "logging EVERY file's `cohort`, `local_path`, `source_url`, and `sha256` in `attempt/data_manifest.json`.\n"
            "2. In `--mode discovery-only`, read ONLY discovery cohorts (must succeed cleanly when ALL held-out cohort files are physically absent!) "
            "and emit `frozen_signature.json`.\n"
        )
        if mode == "deconvolution_survival":
            return base + (
                "3. In `--mode full`, evaluate EVERY required held-out stratum (`spec.heldout_eval_strata`, respecting `spec.required_cohort_min_samples` for BOTH parotid and labial glands in GSE173808 plus GSE23117):\n"
                "   - Emit `attempt/heldout_deconvolution.tsv` (`cohort, tissue, sample_id, label, immune_score, epithelial_score, ihc_cd45, focus_score`) and validate `immune_score` against ground-truth histological `ihc_cd45` and `focus_score` (`deconvolution_validation` in `results.json`).\n"
                "   - Emit `attempt/deconvolution_gene_matrix.tsv` (`cohort_stratum, sample_id, label, immune_score, epithelial_score, gene, expr`) for ALL biomarkers in `spec.published_biomarkers_to_audit` (plus top intrinsic genes), run exact unadjusted vs infiltration-adjusted OLS (`expr ~ label` vs `expr ~ label + immune_score + epithelial_score`) + BH-FDR + attenuation fraction, and report `biomarker_survival_audit` in `results.json`.\n"
                "   - Emit `attempt/heldout_sample_scores.tsv`, `attempt/heldout_gene_stats.tsv`, and `heldout_replication` (exact AUROC, fixed-seed 2,000-permutation p-value, sign concordance) for the locked infiltration-adjusted intrinsic signature, PLUS Open Targets `drug_target_audit` and `limitations_and_validation_note` (>= 60 chars).\n"
                "ZERO synthetic data and ZERO held-out leakage. Verify with `verify_omics_outputs` before finishing."
            )
        if mode == "molecular_endotyping":
            return base + (
                "3. Lock `frozen_signature.json` with BOTH `genes` (>= min_signature_genes) AND `endotype_centroids` (>= 3 pathway endotypes over `ifn1_score, bcell_score, tcell_score, myeloid_score` learned strictly in discovery cohorts).\n"
                "4. In `--mode full`, assign every held-out sample to the nearest frozen discovery centroid without refitting, emit `attempt/heldout_endotypes.tsv` "
                "(`cohort, sample_id, assigned_endotype, ifn1_score, bcell_score, tcell_score, myeloid_score, clinical_trait, clinical_value`), and emit `results.json` with "
                "`heldout_endotype_validation` (exact `silhouette_score`, `kruskal_h`, `kruskal_p`, fixed-seed `permutation_p` using `spec.permutation_seed` & `spec.n_permutations`, and per-endotype clinical/pathway profiles), "
                "`drug_target_audit` (mapping endotypes to Open Targets MONDO_0010030 drug classes), and `limitations_and_validation_note` (>= 60 chars).\n"
                "ZERO synthetic data and ZERO held-out leakage. Verify with `verify_omics_outputs` before finishing."
            )
        return base + (
            "3. In `--mode full`, load locked `frozen_signature.json` (never refit on held-out cohorts!), evaluate EVERY required held-out stratum (`spec.heldout_eval_strata` respecting `spec.required_cohort_min_samples`), "
            "and emit `heldout_sample_scores.tsv`, `heldout_gene_stats.tsv`, and `results.json` (`heldout_replication` with exact `auroc`, fixed-seed `permutation_p`, `sign_concordance_rate`, `sign_concordance_p`, `n_cases`, `n_controls`; "
            "plus Open Targets `drug_target_audit` and `limitations_and_validation_note` >= 60 chars).\n"
            "ZERO synthetic data and ZERO held-out leakage. Verify with `verify_omics_outputs` before finishing."
        )

    def paper_instructions(self, out_dir: Path, problem: dict[str, Any]) -> str:
        return (
            "Write a short, rigorous translational computational immunology paper grounded strictly in the zero-leakage "
            "cross-cohort GEO deconvolution, endotyping, or stratification audit. Explicitly separate: "
            "(1) Verified out-of-sample human-cohort findings (locked discovery weights/centroids, held-out IHC %CD45 validation, "
            "infiltration-adjusted biomarker survival vs artifact collapse, held-out AUROC/endotype clinical separation, and fixed-seed permutation p-values), "
            "(2) Transcriptomic and clinical confounders (bulk cellular heterogeneity, microarray vs RNA-seq dynamic range, immunosuppressive therapy exposure, cohort ascertainment), and "
            "(3) Biological unknowns and prospective clinical/wet-lab validation required. "
            "Zero pasted code, raw hashes, or em dashes."
        )


def create_verifier() -> SjogrensOmicsVerifier:
    return SjogrensOmicsVerifier()
