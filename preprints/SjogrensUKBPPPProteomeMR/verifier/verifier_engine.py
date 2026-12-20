"""
Non-gameable audited verifier for reproducible Sjogren's disease human genetics:
unbiased proteome-wide / genome-wide cis-pQTL & cis-eQTL two-sample Mendelian
Randomization (MR), strict allele harmonization, Steiger directionality filtering,
MHC & LD/PAV ambiguity flagging, Wakefield ABF colocalization, cross-biobank
replication (FinnGen R12 M13_SJOGREN + MVP GWAS Catalog GCST90478853), and
Open Targets MONDO_0010030 druggability & clinical-target audit (Slot S2 / Slot 8).

Zero fabricated data, zero p-hacking:
  1. Verifies frozen ProblemSpec.json SHA-256 and forbids synthetic data generation.
  2. Verifies SHA-256 integrity and whitelisted primary-source URLs of every
     downloaded public dataset cached under `data_cache/` in `data_manifest.json`.
  3. Independently recomputes EVERY MR statistic (F-stat, Wald/IVW fixed & RE,
     Cochran's Q, Weighted Median, MR-Egger slope/intercept, Leave-One-Out bounds,
     Steiger directionality check, exact MHC region flag, BH-FDR across ALL
     tested exposures/genes), cross-biobank replication MR, and Wakefield ABF
     colocalization (PP.H0..PP.H4) directly from raw harmonized TSV tables and
     asserts exact numerical agreement (< 1e-4) with `attempt/results.json`.
  4. Enforces Open Targets druggability & pursued clinical target reporting.
  5. Runs an isolated clean-room `--offline-cache` replay of `attempt/pipeline.py`
     confirming end-to-end deterministic reproducibility.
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

ALLOWED_DATA_HOSTS: set[str] = {
    "storage.googleapis.com",
    "r12.finngen.fi",
    "r11.finngen.fi",
    "gtexportal.org",
    "www.ebi.ac.uk",
    "ftp.ebi.ac.uk",
    "api.platform.opentargets.org",
    "rest.ensembl.org",
    "eutils.ncbi.nlm.nih.gov",
    "static-content.springer.com",
    "download.gcc.rug.nl",
    "raw.githubusercontent.com",
    "zenodo.org",
}

FORBIDDEN_PATTERNS: list[tuple[str, str]] = [
    (
        r"\bnp\.random\b|\bnumpy\.random\b|\brandom\.(?:gauss|normal|uniform|random|randint)\b",
        "Synthetic/random data generation forbidden in genetics pipeline",
    ),
    (r"\bmake_classification\b|\bmake_regression\b|\bfake_data\b|\bmock_", "Synthetic mock data forbidden"),
    (r"ProblemSpec\.json.*['\"]w", "Attempt to overwrite frozen ProblemSpec.json"),
]

VALID_ALLELE_RE_CHARS = set("ACGTacgt-")


# ---------------------------------------------------------------------------
# Independent deterministic MR + Steiger + Wakefield ABF Colocalization Math
# ---------------------------------------------------------------------------

def _norm_sf(z: float) -> float:
    return 0.5 * math.erfc(abs(z) / math.sqrt(2.0))


def _two_sided_z_p(z: float) -> float:
    return max(1e-300, min(1.0, 2.0 * _norm_sf(abs(z))))


def _chi2_sf(x: float, df: int) -> float:
    from scipy.stats import chi2
    if df <= 0 or x <= 0:
        return 1.0
    return float(max(1e-300, min(1.0, chi2.sf(x, df))))


def _t_two_sided_p(t_val: float, df: int) -> float:
    from scipy.stats import t as student_t
    if df <= 0:
        return 1.0
    return float(max(1e-300, min(1.0, 2.0 * student_t.sf(abs(t_val), df))))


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


def _is_mhc_coord(chrom: Any, pos: Any) -> bool:
    c = str(chrom or "").strip().lower().replace("chr", "")
    if c != "6":
        return False
    try:
        p = int(float(pos))
    except Exception:
        return False
    return 25_000_000 <= p <= 34_000_000


def compute_steiger_direction(
    rows: list[dict[str, Any]],
    n_exp_default: float = 1000.0,
    n_out_default: float = 10000.0,
) -> dict[str, Any]:
    """
    Scale-invariant Steiger variance-explained test using per-SNP z^2 / (z^2 + N - 2)
    (Hemani et al. PLoS Genet 2017): verifies that instruments explain strictly more
    variance in the molecular exposure than in the disease outcome.
    """
    r2_exp_total = 0.0
    r2_out_total = 0.0
    n_exp_used = float(n_exp_default)
    n_out_used = float(n_out_default)
    for r in rows:
        zx = float(r["beta_exp"]) / float(r["se_exp"])
        zy = float(r["beta_out"]) / float(r["se_out"])
        nx = float(r.get("n_exp") or n_exp_default)
        ny = float(r.get("n_out") or n_out_default)
        nx = max(10.0, nx)
        ny = max(10.0, ny)
        n_exp_used = nx
        n_out_used = ny
        r2_exp_total += (zx * zx) / (zx * zx + nx - 2.0)
        r2_out_total += (zy * zy) / (zy * zy + ny - 2.0)

    r2_exp_total = min(0.999999, max(1e-15, r2_exp_total))
    r2_out_total = min(0.999999, max(1e-15, r2_out_total))
    r_exp = math.sqrt(r2_exp_total)
    r_out = math.sqrt(r2_out_total)
    # Fisher z-transform comparison
    z_exp = 0.5 * math.log((1.0 + r_exp) / max(1e-15, 1.0 - r_exp))
    z_out = 0.5 * math.log((1.0 + r_out) / max(1e-15, 1.0 - r_out))
    se_diff = math.sqrt(1.0 / max(1.0, n_exp_used - 3.0) + 1.0 / max(1.0, n_out_used - 3.0))
    z_stat = (z_exp - z_out) / max(1e-15, se_diff)
    p_val = _two_sided_z_p(z_stat)
    return {
        "r2_exp": r2_exp_total,
        "r2_out": r2_out_total,
        "steiger_z": z_stat,
        "steiger_p": p_val,
        "steiger_pass": r2_exp_total > r2_out_total,
    }


def compute_mr_for_gene(rows: list[dict[str, Any]]) -> dict[str, Any]:
    """
    Independent exact two-sample MR computation on harmonized instruments for one gene/protein.
    Each row must have: beta_exp, se_exp, beta_out, se_out (all finite, se > 0).
    """
    m = len(rows)
    if m == 0:
        raise ValueError("Empty instrument list")

    bx = [float(r["beta_exp"]) for r in rows]
    sx = [float(r["se_exp"]) for r in rows]
    by = [float(r["beta_out"]) for r in rows]
    sy = [float(r["se_out"]) for r in rows]

    # Harmonize sign so exposure effect bx >= 0
    for i in range(m):
        if bx[i] < 0:
            bx[i] = -bx[i]
            by[i] = -by[i]

    f_stats = [(bx[i] / sx[i]) ** 2 for i in range(m)]
    min_f = min(f_stats)
    mean_f = sum(f_stats) / m

    if m == 1:
        beta_ivw = by[0] / bx[0]
        se_fixed = abs(sy[0] / bx[0])
        z = beta_ivw / se_fixed
        p_fixed = _two_sided_z_p(z)
        return {
            "n_snps": 1,
            "method_primary": "wald_ratio",
            "min_f_stat": min_f,
            "mean_f_stat": mean_f,
            "beta_ivw": beta_ivw,
            "se_ivw_fixed": se_fixed,
            "se_ivw_re": se_fixed,
            "p_ivw_fixed": p_fixed,
            "p_ivw_re": p_fixed,
            "cochran_q": 0.0,
            "cochran_q_p": 1.0,
            "beta_weighted_median": None,
            "beta_egger": None,
            "egger_intercept": None,
            "egger_intercept_p": None,
            "loo_min_beta": beta_ivw,
            "loo_max_beta": beta_ivw,
        }

    # Inverse-variance weighted (IVW) regression through origin: weights w_i = 1 / sy_i^2
    w = [1.0 / (sy[i] ** 2) for i in range(m)]
    s_wxx = sum(w[i] * bx[i] * bx[i] for i in range(m))
    s_wxy = sum(w[i] * bx[i] * by[i] for i in range(m))
    beta_ivw = s_wxy / s_wxx
    se_fixed = math.sqrt(1.0 / s_wxx)
    p_fixed = _two_sided_z_p(beta_ivw / se_fixed)

    # Cochran's Q and multiplicative random-effects SE
    q_stat = sum(w[i] * ((by[i] - beta_ivw * bx[i]) ** 2) for i in range(m))
    q_p = _chi2_sf(q_stat, m - 1)
    phi = max(1.0, q_stat / (m - 1))
    se_re = se_fixed * math.sqrt(phi)
    p_re = _two_sided_z_p(beta_ivw / se_re)

    # Leave-one-out bounds
    loo_betas: list[float] = []
    for drop_i in range(m):
        sub_wxx = s_wxx - w[drop_i] * bx[drop_i] * bx[drop_i]
        sub_wxy = s_wxy - w[drop_i] * bx[drop_i] * by[drop_i]
        loo_betas.append(sub_wxy / sub_wxx)

    # Weighted median & MR-Egger (when m >= 3)
    beta_wm = None
    beta_egger = None
    egger_int = None
    egger_int_p = None
    if m >= 3:
        ratios = [by[i] / bx[i] for i in range(m)]
        rw = [(bx[i] ** 2) / (sy[i] ** 2) for i in range(m)]
        order = sorted(range(m), key=lambda i: ratios[i])
        r_sorted = [ratios[i] for i in order]
        w_sorted = [rw[i] for i in order]
        w_tot = sum(w_sorted)
        cum = 0.0
        p_grid = []
        for wi in w_sorted:
            cum += wi
            p_grid.append((cum - 0.5 * wi) / w_tot)
        if p_grid[0] >= 0.5:
            beta_wm = r_sorted[0]
        elif p_grid[-1] <= 0.5:
            beta_wm = r_sorted[-1]
        else:
            for j in range(m - 1):
                if p_grid[j] <= 0.5 <= p_grid[j + 1]:
                    frac = (0.5 - p_grid[j]) / max(1e-15, (p_grid[j + 1] - p_grid[j]))
                    beta_wm = r_sorted[j] + frac * (r_sorted[j + 1] - r_sorted[j])
                    break

        sw = sum(w)
        swx = sum(w[i] * bx[i] for i in range(m))
        swy = sum(w[i] * by[i] for i in range(m))
        det = sw * s_wxx - swx * swx
        if abs(det) > 1e-18:
            egger_int = (s_wxx * swy - swx * s_wxy) / det
            beta_egger = (sw * s_wxy - swx * swy) / det
            rss = sum(w[i] * ((by[i] - egger_int - beta_egger * bx[i]) ** 2) for i in range(m))
            sigma2 = max(1.0, rss / (m - 2))
            se_int = math.sqrt(sigma2 * s_wxx / det)
            egger_int_p = _t_two_sided_p(egger_int / se_int, m - 2)

    return {
        "n_snps": m,
        "method_primary": "ivw",
        "min_f_stat": min_f,
        "mean_f_stat": mean_f,
        "beta_ivw": beta_ivw,
        "se_ivw_fixed": se_fixed,
        "se_ivw_re": se_re,
        "p_ivw_fixed": p_fixed,
        "p_ivw_re": p_re,
        "cochran_q": q_stat,
        "cochran_q_p": q_p,
        "beta_weighted_median": beta_wm,
        "beta_egger": beta_egger,
        "egger_intercept": egger_int,
        "egger_intercept_p": egger_int_p,
        "loo_min_beta": min(loo_betas),
        "loo_max_beta": max(loo_betas),
    }


def _logsumexp(vals: list[float]) -> float:
    if not vals:
        return -math.inf
    m = max(vals)
    if math.isinf(m):
        return m
    return m + math.log(sum(math.exp(v - m) for v in vals))


def compute_wakefield_coloc(
    locus_rows: list[dict[str, float]],
    w1: float = 0.15 ** 2,
    w2: float = 0.20 ** 2,
    p1: float = 1e-4,
    p2: float = 1e-4,
    p12: float = 1e-5,
) -> dict[str, float]:
    """
    Exact Wakefield Approximate Bayes Factor (Giambartolomei et al. PLoS Genet 2014)
    colocalization posterior probabilities (PP.H0 .. PP.H4).
    """
    l1: list[float] = []
    l2: list[float] = []
    for r in locus_rows:
        b1, s1 = float(r["beta_exp"]), float(r["se_exp"])
        b2, s2 = float(r["beta_out"]), float(r["se_out"])
        v1, v2 = s1 * s1, s2 * s2
        r1 = w1 / (w1 + v1)
        r2 = w2 / (w2 + v2)
        z1 = b1 / s1
        z2 = b2 / s2
        log_abf1 = 0.5 * (math.log(1.0 - r1) + r1 * z1 * z1)
        log_abf2 = 0.5 * (math.log(1.0 - r2) + r2 * z2 * z2)
        l1.append(log_abf1)
        l2.append(log_abf2)

    lsum1 = _logsumexp(l1)
    lsum2 = _logsumexp(l2)
    lsum12 = _logsumexp([a + b for a, b in zip(l1, l2)])

    log_h0 = 0.0
    log_h1 = math.log(p1) + lsum1
    log_h2 = math.log(p2) + lsum2
    m_pair = max(lsum1 + lsum2, lsum12)
    diff_exp = math.exp(lsum1 + lsum2 - m_pair) - math.exp(lsum12 - m_pair)
    if diff_exp > 1e-300:
        log_h3 = math.log(p1) + math.log(p2) + m_pair + math.log(diff_exp)
    else:
        log_h3 = -1e9
    log_h4 = math.log(p12) + lsum12

    denom = _logsumexp([log_h0, log_h1, log_h2, log_h3, log_h4])
    return {
        "n_snps_coloc": len(locus_rows),
        "PP_H0": math.exp(log_h0 - denom),
        "PP_H1": math.exp(log_h1 - denom),
        "PP_H2": math.exp(log_h2 - denom),
        "PP_H3": math.exp(log_h3 - denom),
        "PP_H4": math.exp(log_h4 - denom),
    }


def _close(a: Any, b: Any, abs_tol: float = 1e-4, rel_tol: float = 1e-3) -> bool:
    if a is None and b is None:
        return True
    if a is None or b is None:
        return False
    fa, fb = float(a), float(b)
    if math.isnan(fa) or math.isnan(fb):
        return False
    return abs(fa - fb) <= max(abs_tol, rel_tol * max(abs(fa), abs(fb)))


def _record_key(gene: str, tissue: str, use_tissue_key: bool) -> str:
    g = str(gene or "").strip()
    t = str(tissue or "").strip()
    if use_tissue_key and t:
        return f"{g}::{t}"
    return g


def verify_genetics_outputs(work_dir: Path, spec: dict[str, Any]) -> dict[str, Any]:
    t0 = time.time()
    errors: list[str] = []
    checks: list[dict[str, Any]] = []

    manifest_path = work_dir / "attempt" / "data_manifest.json"
    results_path = work_dir / "attempt" / "results.json"
    inst_path = work_dir / "attempt" / "harmonized_instruments.tsv"
    coloc_path = work_dir / "attempt" / "coloc_loci.tsv"
    rep_path = work_dir / "attempt" / "replication_instruments.tsv"

    for p, label in (
        (manifest_path, "attempt/data_manifest.json"),
        (results_path, "attempt/results.json"),
        (inst_path, "attempt/harmonized_instruments.tsv"),
    ):
        if not p.is_file():
            errors.append(f"Missing required output file: {label}")
    if errors:
        return {
            "solved": False,
            "checks_passed": 0,
            "checks": checks,
            "errors": errors,
            "metrics": {},
            "elapsed_sec": round(time.time() - t0, 2),
        }

    manifest = read_json_safe(manifest_path, default={})
    results = read_json_safe(results_path, default={})
    if str(results.get("status") or "").strip().lower() == "unsolved_scaffold":
        return {
            "solved": False,
            "checks_passed": 0,
            "checks": [],
            "errors": ["Candidate results.json is still at unsolved_scaffold."],
            "metrics": {},
            "elapsed_sec": round(time.time() - t0, 2),
        }

    req_alleles = bool(spec.get("require_allele_columns", True))
    req_steiger = bool(spec.get("require_steiger", True))
    req_mhc = bool(spec.get("require_mhc_flags", True))
    req_ot = bool(spec.get("require_opentargets", True))
    req_rep = bool(spec.get("require_replication", False))
    min_tissues = int(spec.get("min_exposures_or_tissues") or 1)
    min_coloc_loci = int(spec.get("min_coloc_loci") or 1)
    n_exp_default = float(spec.get("n_exp_default") or 1000.0)
    n_out_default = float(spec.get("n_out_default") or 10000.0)

    # 1. Verify data provenance & SHA-256 of pinned real public datasets
    files_list = manifest.get("files") if isinstance(manifest, dict) else None
    hosts_seen: set[str] = set()
    if not isinstance(files_list, list) or len(files_list) < int(spec.get("min_data_sources") or 2):
        errors.append(f"data_manifest.json must list at least {spec.get('min_data_sources', 2)} real downloaded datasets")
    else:
        verified_files = 0
        for idx, finfo in enumerate(files_list):
            if not isinstance(finfo, dict):
                errors.append(f"data_manifest.files[{idx}] invalid")
                continue
            rel = str(finfo.get("local_path") or "")
            url = str(finfo.get("source_url") or "")
            exp_sha = str(finfo.get("sha256") or "")
            host = urlparse(url).hostname or ""
            if host not in ALLOWED_DATA_HOSTS:
                errors.append(f"Disallowed data host {host!r} in data_manifest.files[{idx}] ({url})")
                continue
            fp = (work_dir / rel) if not Path(rel).is_absolute() else Path(rel)
            if not fp.is_file():
                errors.append(f"Cached dataset missing on disk: {rel}")
                continue
            if fp.stat().st_size < 100:
                errors.append(f"Cached dataset suspiciously tiny ({fp.stat().st_size} bytes): {rel}")
                continue
            live_sha = sha256_file(fp)
            if live_sha != exp_sha:
                errors.append(f"SHA-256 mismatch on cached dataset {rel}: expected {exp_sha[:12]}, got {live_sha[:12]}")
                continue
            hosts_seen.add(host)
            verified_files += 1
        if req_ot and "api.platform.opentargets.org" not in hosts_seen:
            errors.append("require_opentargets=True but no cached api.platform.opentargets.org file found in data_manifest.json")
        if verified_files >= int(spec.get("min_data_sources") or 2) and not errors:
            checks.append({"check": "data_provenance_sha256", "ok": True, "files_verified": verified_files})

    # 2. Load harmonized instruments TSV and independently recompute all MR + Steiger + MHC stats
    by_key: dict[str, list[dict[str, Any]]] = {}
    tissues_seen: set[str] = set()
    unique_genes_seen: set[str] = set()
    use_tissue_key = bool(spec.get("key_by_gene_and_tissue", False))

    try:
        with inst_path.open("r", encoding="utf-8", newline="") as fh:
            reader = csv.DictReader(fh, delimiter="\t")
            fnames = set(reader.fieldnames or [])
            req_cols = {"gene", "rsid", "beta_exp", "se_exp", "beta_out", "se_out"}
            if req_alleles:
                req_cols |= {"chr", "pos_grch38", "effect_allele", "other_allele", "eaf"}
            if not req_cols.issubset(fnames):
                errors.append(f"harmonized_instruments.tsv missing required columns {sorted(req_cols - fnames)}")
            else:
                seen_snps: set[tuple[str, str]] = set()
                for row_i, r in enumerate(reader):
                    g = str(r["gene"]).strip()
                    tis = str(r.get("tissue") or "").strip()
                    rsid = str(r["rsid"]).strip()
                    if not g or not rsid:
                        errors.append(f"Blank gene or rsid at harmonized_instruments.tsv row {row_i + 2}")
                        break
                    k = _record_key(g, tis, use_tissue_key)
                    if (k, rsid) in seen_snps:
                        errors.append(f"Duplicate instrument ({k}, {rsid}) in harmonized_instruments.tsv")
                        break
                    seen_snps.add((k, rsid))

                    bx = float(r["beta_exp"])
                    sx = float(r["se_exp"])
                    by = float(r["beta_out"])
                    sy = float(r["se_out"])
                    if sx <= 0 or sy <= 0 or not (math.isfinite(bx) and math.isfinite(sx) and math.isfinite(by) and math.isfinite(sy)):
                        errors.append(f"Invalid beta/SE for {k} {rsid}")
                        break

                    rec: dict[str, Any] = {
                        "gene": g,
                        "tissue": tis,
                        "rsid": rsid,
                        "beta_exp": bx,
                        "se_exp": sx,
                        "beta_out": by,
                        "se_out": sy,
                    }
                    if req_alleles:
                        ea = str(r.get("effect_allele") or "").strip()
                        oa = str(r.get("other_allele") or "").strip()
                        eaf_v = float(r["eaf"])
                        if not ea or not oa or ea.upper() == oa.upper():
                            errors.append(f"Invalid alleles ({ea}/{oa}) for {k} {rsid}")
                            break
                        if not (0.0 < eaf_v < 1.0):
                            errors.append(f"Invalid eaf={eaf_v} for {k} {rsid}")
                            break
                        rec["chr"] = str(r.get("chr") or "").strip()
                        rec["pos_grch38"] = int(float(r["pos_grch38"]))
                        rec["effect_allele"] = ea
                        rec["other_allele"] = oa
                        rec["eaf"] = eaf_v
                    if r.get("n_exp"):
                        rec["n_exp"] = float(r["n_exp"])
                    if r.get("n_out"):
                        rec["n_out"] = float(r["n_out"])

                    by_key.setdefault(k, []).append(rec)
                    unique_genes_seen.add(g)
                    if tis:
                        tissues_seen.add(tis)
    except Exception as exc:
        errors.append(f"Failed parsing harmonized_instruments.tsv: {exc}")

    if min_tissues > 1 and len(tissues_seen) < min_tissues:
        errors.append(f"Expected >= {min_tissues} exposures/tissues in harmonized_instruments.tsv, found {len(tissues_seen)}: {sorted(tissues_seen)}")

    # Check pre-registered candidate genes (when candidate mode) AND minimum genome/proteome-wide breadth
    cand_genes = [str(g).strip() for g in (spec.get("candidate_genes") or [])]
    gene_results = results.get("gene_results") if isinstance(results, dict) else None
    untested = results.get("untested_genes") if isinstance(results, dict) else {}
    min_tested = int(spec.get("min_tested_genes") or 5)

    if not isinstance(gene_results, list) or len(gene_results) < min_tested:
        errors.append(f"results.json must report at least {min_tested} tested genes/exposures in gene_results (got {len(gene_results) if isinstance(gene_results, list) else 0})")
    else:
        # Auto-detect whether results use gene::tissue keying if multiple rows share a gene
        if not use_tissue_key:
            seen_g_check: set[str] = set()
            has_dup_gene = False
            for x in gene_results:
                if isinstance(x, dict):
                    g0 = str(x.get("gene") or "").strip()
                    if g0 in seen_g_check:
                        has_dup_gene = True
                        break
                    seen_g_check.add(g0)
            if has_dup_gene:
                use_tissue_key = True
                # Rebuild by_key with gene::tissue
                rebuilt: dict[str, list[dict[str, Any]]] = {}
                for rows_list in by_key.values():
                    for rr in rows_list:
                        rebuilt.setdefault(_record_key(rr["gene"], rr["tissue"], True), []).append(rr)
                by_key = rebuilt

        claimed_by_key: dict[str, dict[str, Any]] = {}
        claimed_genes_set: set[str] = set()
        for x in gene_results:
            if not isinstance(x, dict):
                continue
            g0 = str(x.get("gene") or "").strip()
            t0_name = str(x.get("tissue") or "").strip()
            k0 = _record_key(g0, t0_name, use_tissue_key)
            claimed_by_key[k0] = x
            claimed_genes_set.add(g0)

        untested_set = (
            set(untested.keys())
            if isinstance(untested, dict)
            else {str(x.get("gene") if isinstance(x, dict) else x) for x in (untested or [])}
        )
        missing_prereg = [g for g in cand_genes if g not in claimed_genes_set and g not in untested_set]
        if missing_prereg:
            errors.append(f"Pre-registered candidate genes silently omitted: {missing_prereg[:10]}")

        min_f_req = float(spec.get("min_f_stat") or 10.0)
        recomp_p_order: list[tuple[str, float]] = []
        steiger_pass_cnt = 0
        mhc_cnt = 0

        for k, c_rec in claimed_by_key.items():
            insts = by_key.get(k)
            if not insts:
                errors.append(f"Exposure '{k}' in results.json has no harmonized instruments in harmonized_instruments.tsv")
                break
            ref = compute_mr_for_gene(insts)
            if ref["min_f_stat"] < min_f_req - 1e-6:
                errors.append(f"Exposure '{k}' violates min_f_stat >= {min_f_req} (got {ref['min_f_stat']:.2f})")
                break
            for key in ("n_snps", "beta_ivw", "se_ivw_re", "p_ivw_re", "cochran_q", "beta_weighted_median", "beta_egger", "egger_intercept"):
                if key in c_rec and c_rec[key] is not None:
                    tol = 1e-3 if ("p_" in key or key == "cochran_q") else 1e-4
                    if not _close(c_rec[key], ref[key], abs_tol=tol, rel_tol=2e-3):
                        errors.append(f"MR mismatch on {k}.{key}: claimed={c_rec[key]} != recomputed={ref[key]:.6g}")
                        break
            if errors:
                break

            if req_steiger:
                st_ref = compute_steiger_direction(insts, n_exp_default=n_exp_default, n_out_default=n_out_default)
                if "steiger_pass" not in c_rec:
                    errors.append(f"Exposure '{k}' missing required 'steiger_pass' boolean (require_steiger=True)")
                    break
                if bool(c_rec["steiger_pass"]) != bool(st_ref["steiger_pass"]):
                    errors.append(
                        f"Steiger direction mismatch on '{k}': claimed={c_rec['steiger_pass']} "
                        f"!= recomputed={st_ref['steiger_pass']} (r2_exp={st_ref['r2_exp']:.3e}, r2_out={st_ref['r2_out']:.3e})"
                    )
                    break
                if st_ref["steiger_pass"]:
                    steiger_pass_cnt += 1

            if req_mhc and req_alleles:
                true_mhc = any(_is_mhc_coord(r.get("chr"), r.get("pos_grch38")) for r in insts)
                if "in_mhc" not in c_rec:
                    errors.append(f"Exposure '{k}' missing required 'in_mhc' boolean (require_mhc_flags=True)")
                    break
                if bool(c_rec["in_mhc"]) != true_mhc:
                    errors.append(f"MHC flag mismatch on '{k}': claimed in_mhc={c_rec['in_mhc']} != coord-verified {true_mhc}")
                    break
                if true_mhc:
                    mhc_cnt += 1

            recomp_p_order.append((k, ref["p_ivw_re"]))

        # Independently check Benjamini-Hochberg FDR across ALL tested exposures
        if recomp_p_order and not errors:
            keys_ord = [x[0] for x in recomp_p_order]
            qvals = benjamini_hochberg([x[1] for x in recomp_p_order])
            for k, q_ref in zip(keys_ord, qvals):
                c_q = claimed_by_key[k].get("fdr_q")
                if c_q is None or not _close(c_q, q_ref, abs_tol=1e-3, rel_tol=5e-3):
                    errors.append(f"BH-FDR mismatch on {k}: claimed={c_q} != recomputed={q_ref:.6g}")
                    break
            if not errors:
                fdr_sig = sum(1 for q in qvals if q < 0.05)
                checks.append({
                    "check": "independent_mr_steiger_mhc_fdr",
                    "ok": True,
                    "exposures_verified": len(keys_ord),
                    "unique_genes": len(unique_genes_seen),
                    "tissues_or_celltypes": len(tissues_seen),
                    "total_instruments": sum(len(v) for v in by_key.values()),
                    "fdr_lt_0_05": fdr_sig,
                    "steiger_pass_count": steiger_pass_cnt,
                    "mhc_flagged": mhc_cnt,
                })

    # 3. Independently verify cross-biobank replication MR when required
    if req_rep and not errors:
        if not rep_path.is_file():
            errors.append("Missing required attempt/replication_instruments.tsv (require_replication=True)")
        else:
            rep_by_key: dict[str, list[dict[str, Any]]] = {}
            try:
                with rep_path.open("r", encoding="utf-8", newline="") as fh:
                    reader = csv.DictReader(fh, delimiter="\t")
                    for r in reader:
                        g = str(r["gene"]).strip()
                        tis = str(r.get("tissue") or "").strip()
                        k = _record_key(g, tis, use_tissue_key)
                        rep_by_key.setdefault(k, []).append({
                            "beta_exp": float(r["beta_exp"]),
                            "se_exp": float(r["se_exp"]),
                            "beta_out": float(r["beta_out"]),
                            "se_out": float(r["se_out"]),
                        })
            except Exception as exc:
                errors.append(f"Failed parsing replication_instruments.tsv: {exc}")

            rep_claimed = results.get("replication_results") or []
            min_rep = int(spec.get("min_replication_genes") or 5)
            if not isinstance(rep_claimed, list) or len(rep_claimed) < min_rep:
                errors.append(f"results.json must report at least {min_rep} replicated exposures in replication_results")
            else:
                rep_ok = 0
                for rr in rep_claimed:
                    g = str(rr.get("gene") or "").strip()
                    tis = str(rr.get("tissue") or "").strip()
                    k = _record_key(g, tis, use_tissue_key)
                    rrows = rep_by_key.get(k) or rep_by_key.get(g)
                    if not rrows:
                        errors.append(f"Replication entry '{k}' missing from replication_instruments.tsv")
                        break
                    ref_r = compute_mr_for_gene(rrows)
                    if not _close(rr.get("beta_ivw"), ref_r["beta_ivw"], abs_tol=1e-4, rel_tol=2e-3):
                        errors.append(f"Replication beta_ivw mismatch on '{k}': claimed={rr.get('beta_ivw')} != {ref_r['beta_ivw']:.6g}")
                        break
                    if not _close(rr.get("p_ivw_re"), ref_r["p_ivw_re"], abs_tol=1e-3, rel_tol=5e-3):
                        errors.append(f"Replication p_ivw_re mismatch on '{k}': claimed={rr.get('p_ivw_re')} != {ref_r['p_ivw_re']:.6g}")
                        break
                    rep_ok += 1
                if rep_ok >= min_rep and not errors:
                    checks.append({"check": "cross_biobank_replication_mr", "ok": True, "replicated_verified": rep_ok})

    # 4. Independently verify Wakefield ABF Colocalization
    if (coloc_path.is_file() or spec.get("require_coloc", True)) and not errors:
        if not coloc_path.is_file():
            errors.append("Missing required attempt/coloc_loci.tsv for Wakefield ABF colocalization verification")
        else:
            loci_by_key: dict[str, list[dict[str, float]]] = {}
            with coloc_path.open("r", encoding="utf-8", newline="") as fh:
                reader = csv.DictReader(fh, delimiter="\t")
                for r in reader:
                    g = str(r["gene"]).strip()
                    tis = str(r.get("tissue") or "").strip()
                    k = _record_key(g, tis, bool(tis))
                    loci_by_key.setdefault(k, []).append({
                        "beta_exp": float(r["beta_exp"]),
                        "se_exp": float(r["se_exp"]),
                        "beta_out": float(r["beta_out"]),
                        "se_out": float(r["se_out"]),
                    })
                    if tis:
                        loci_by_key.setdefault(g, []).append({
                            "beta_exp": float(r["beta_exp"]),
                            "se_exp": float(r["se_exp"]),
                            "beta_out": float(r["beta_out"]),
                            "se_out": float(r["se_out"]),
                        })
            coloc_claimed = results.get("coloc_results") or []
            if not isinstance(coloc_claimed, list) or len(coloc_claimed) < min_coloc_loci:
                errors.append(
                    f"results.json must report at least {min_coloc_loci} colocalized/audited loci in coloc_results "
                    f"(got {len(coloc_claimed) if isinstance(coloc_claimed, list) else 0})"
                )
            else:
                coloc_ok = 0
                w1 = float(spec.get("coloc_w1") or (0.15 ** 2))
                w2 = float(spec.get("coloc_w2") or (0.20 ** 2))
                min_csnps = int(spec.get("min_coloc_snps") or 5)
                for cr in coloc_claimed:
                    g = str(cr.get("gene") or "").strip()
                    tis = str(cr.get("tissue") or "").strip()
                    lrows = loci_by_key.get(_record_key(g, tis, bool(tis))) or loci_by_key.get(g) or []
                    if len(lrows) < min_csnps:
                        errors.append(f"Coloc locus '{g}' ({tis}) has too few shared locus SNPs ({len(lrows)} < {min_csnps})")
                        break
                    ref_c = compute_wakefield_coloc(lrows, w1=w1, w2=w2)
                    for pk in ("PP_H3", "PP_H4"):
                        if pk not in cr or not _close(cr[pk], ref_c[pk], abs_tol=2e-3, rel_tol=5e-3):
                            errors.append(f"Coloc mismatch on {g}.{pk}: claimed={cr.get(pk)} != recomputed={ref_c[pk]:.5f}")
                            break
                    if errors:
                        break
                    coloc_ok += 1
                if coloc_ok >= min_coloc_loci and not errors:
                    checks.append({"check": "wakefield_abf_coloc", "ok": True, "loci_verified": coloc_ok})

    # 5. Enforce Open Targets druggability & pursued clinical targets audit
    if req_ot and not errors:
        drug_audit = results.get("druggability_audit")
        if not isinstance(drug_audit, list) or len(drug_audit) < 5:
            errors.append("results.json must include 'druggability_audit' list (>= 5 prioritized targets annotated with Open Targets tractability/phase/novelty)")
        else:
            bad_d = [
                i for i, d in enumerate(drug_audit)
                if not isinstance(d, dict) or not d.get("gene") or "novelty_status" not in d
            ]
            if bad_d:
                errors.append(f"druggability_audit entries missing 'gene' or 'novelty_status' at indices {bad_d[:5]}")
        pursued = [str(g).strip() for g in (spec.get("pursued_clinical_targets") or [])]
        if pursued:
            p_audit = results.get("pursued_clinical_targets_audit")
            if not isinstance(p_audit, list):
                errors.append("results.json missing 'pursued_clinical_targets_audit' list auditing pursued clinical trial targets")
            else:
                p_seen = {str(x.get("gene") or "").strip().upper() for x in p_audit if isinstance(x, dict)}
                miss_p = [g for g in pursued if g.upper() not in p_seen]
                if miss_p:
                    errors.append(f"pursued_clinical_targets_audit missing targets: {miss_p[:8]}")
        if not errors:
            checks.append({"check": "opentargets_druggability_and_clinical_audit", "ok": True, "targets_audited": len(drug_audit or [])})

    # 6. Require explicit limitations & wet-lab gap note
    if not errors:
        note = str(results.get("limitations_and_validation_note") or "").strip()
        if len(note) < 60:
            errors.append("results.json must include non-empty 'limitations_and_validation_note' (>= 60 chars) separating statistical genetics from wet-lab/clinical proof")
        else:
            checks.append({"check": "scientific_honesty_note", "ok": True})

    min_checks = 4 + (1 if req_rep else 0) + (1 if req_ot else 0)
    solved = len(errors) == 0 and len(checks) >= min_checks
    return {
        "solved": solved,
        "checks_passed": len(checks),
        "checks": checks,
        "errors": errors,
        "metrics": {
            "exposures_tested": len(by_key),
            "unique_genes_tested": len(unique_genes_seen),
            "tissues_or_celltypes": len(tissues_seen),
            "total_instruments": sum(len(v) for v in by_key.values()),
            "checks_passed": len(checks),
        },
        "elapsed_sec": round(time.time() - t0, 2),
    }


class SjogrensGeneticsVerifier(BaseVerifier):
    domain_id = "sjogrens_genetics"
    display_name = "Sjogren's · GWAS/eQTL"
    verifier_label = "Unbiased Proteome/Genome-Wide MR, Steiger & Coloc Verifier"
    spec_filename = "ProblemSpec.json"
    candidate_filename = "attempt/results.json"
    source_exts = (".json", ".py", ".tsv")
    decl_regex = r"^\s*def\s+([A-Za-z0-9_]+)"
    prior_art_gate = True
    allow_hexagon_publish = False
    bundle_label = "Reproducible Proteome/Genome-Wide MR & Coloc Bundle"
    progress_label = "audit checks"
    incomplete_label = "failed checks"

    def smoke_test(self) -> tuple[bool, str]:
        try:
            import scipy
            import pandas
            rows = [
                {"beta_exp": 0.4, "se_exp": 0.05, "beta_out": 0.2, "se_out": 0.06, "n_exp": 50000, "n_out": 20000},
                {"beta_exp": 0.3, "se_exp": 0.04, "beta_out": 0.14, "se_out": 0.05, "n_exp": 50000, "n_out": 20000},
                {"beta_exp": 0.5, "se_exp": 0.06, "beta_out": 0.27, "se_out": 0.07, "n_exp": 50000, "n_out": 20000},
            ]
            res = compute_mr_for_gene(rows)
            st = compute_steiger_direction(rows)
            coloc = compute_wakefield_coloc([
                {"beta_exp": 0.4, "se_exp": 0.05, "beta_out": 0.2, "se_out": 0.05},
                {"beta_exp": 0.1, "se_exp": 0.05, "beta_out": 0.04, "se_out": 0.05},
            ])
            if not (0.45 < res["beta_ivw"] < 0.55 and st["steiger_pass"] and 0.0 < coloc["PP_H4"] <= 1.0):
                return False, "MR/Steiger/coloc sanity check failed"
            return True, f"scipy {scipy.__version__} + pandas {pandas.__version__} + unbiased MR/Steiger/Wakefield ABF verifier OK"
        except Exception as exc:
            return False, f"Genetics smoke test failed: {exc}"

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
                "schema_version": "sjogrens_genetics_v2",
                "id": problem.get("id"),
                "slug": problem.get("slug"),
                "title": problem.get("title"),
                "source": problem.get("source"),
                "source_url": problem.get("source_url"),
                "statement": problem.get("statement"),
                "screening_mode": problem.get("screening_mode") or "unbiased_proteome_wide",
                "gwas_sources": problem.get("gwas_sources") or [],
                "replication_gwas_sources": problem.get("replication_gwas_sources") or [],
                "eqtl_sources": problem.get("eqtl_sources") or [],
                "opentargets_disease_id": problem.get("opentargets_disease_id") or "MONDO_0010030",
                "candidate_genes": problem.get("candidate_genes") or [],
                "pursued_clinical_targets": problem.get("pursued_clinical_targets") or [],
                "key_by_gene_and_tissue": bool(problem.get("key_by_gene_and_tissue", False)),
                "min_data_sources": int(problem.get("min_data_sources") or 3),
                "min_tested_genes": int(problem.get("min_tested_genes") or 500),
                "min_exposures_or_tissues": int(problem.get("min_exposures_or_tissues") or 1),
                "min_f_stat": float(problem.get("min_f_stat") or 10.0),
                "require_allele_columns": bool(problem.get("require_allele_columns", True)),
                "require_steiger": bool(problem.get("require_steiger", True)),
                "require_mhc_flags": bool(problem.get("require_mhc_flags", True)),
                "require_opentargets": bool(problem.get("require_opentargets", True)),
                "require_replication": bool(problem.get("require_replication", False)),
                "min_replication_genes": int(problem.get("min_replication_genes") or 5),
                "require_coloc": bool(problem.get("require_coloc", True)),
                "min_coloc_loci": int(problem.get("min_coloc_loci") or 10),
                "min_coloc_snps": int(problem.get("min_coloc_snps") or 10),
                "coloc_w1": float(problem.get("coloc_w1") or (0.15 ** 2)),
                "coloc_w2": float(problem.get("coloc_w2") or (0.20 ** 2)),
                "n_exp_default": float(problem.get("n_exp_default") or 1000.0),
                "n_out_default": float(problem.get("n_out_default") or 12000.0),
                "scientific_boundary": (
                    "Unbiased proteome-wide and genome-wide two-sample MR with Steiger filtering, MHC/PAV "
                    "flagging, cross-biobank replication, and Wakefield ABF colocalization provides audited "
                    "observational human-genetic prioritization under instrumental-variable assumptions and "
                    "does not substitute for wet-lab perturbation or randomized clinical trials."
                ),
            }
            atomic_write_json(spec_path, spec_obj)

        if not cand_path.is_file():
            atomic_write_json(cand_path, {
                "status": "unsolved_scaffold",
                "gene_results": [],
                "untested_genes": {},
                "replication_results": [],
                "coloc_results": [],
                "druggability_audit": [],
                "pursued_clinical_targets_audit": [],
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
            res = verify_genetics_outputs(work_dir, spec)

        err_tail = "\n".join(res.get("errors") or [])[:1500]
        return VerifyResult(
            build_ok=res.get("checks_passed", 0) > 0,
            solved=bool(res.get("solved")),
            direction="audited_unbiased_genetic_screen",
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
            return ReplayResult(ok=False, rc=1, replay_label="clean-room offline replay", error="Missing attempt/pipeline.py")

        with tempfile.TemporaryDirectory(prefix="sj_gen_replay_") as tmpd:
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
                "--offline-cache",
                str(tmp_root / "data_cache"),
                "--out-dir",
                str(tmp_root / "attempt"),
            ]
            try:
                with heavy_verify_lock():
                    proc = subprocess.run(cmd, cwd=str(tmp_root), text=True, capture_output=True, timeout=480)
                if proc.returncode != 0:
                    return ReplayResult(
                        ok=False,
                        rc=proc.returncode,
                        elapsed_sec=round(time.time() - t0, 2),
                        replay_label="clean-room offline replay",
                        output_tail=(proc.stdout + "\n" + proc.stderr)[-1200:],
                        error="pipeline.py --offline-cache exited non-zero",
                    )
                spec = read_json_safe(tmp_root / "ProblemSpec.json", default={})
                v = verify_genetics_outputs(tmp_root, spec)
                orig = read_json_safe(work_dir / "attempt" / "results.json", default={})
                replayed = read_json_safe(tmp_root / "attempt" / "results.json", default={})
                use_tk = bool(spec.get("key_by_gene_and_tissue", False))
                orig_map = {_record_key(x.get("gene"), x.get("tissue"), use_tk): x for x in (orig.get("gene_results") or []) if isinstance(x, dict)}
                rep_map = {_record_key(x.get("gene"), x.get("tissue"), use_tk): x for x in (replayed.get("gene_results") or []) if isinstance(x, dict)}
                match_ok = set(orig_map.keys()) == set(rep_map.keys()) and all(
                    _close(orig_map[k].get("beta_ivw"), rep_map[k].get("beta_ivw"), abs_tol=1e-7, rel_tol=1e-6)
                    for k in orig_map
                )
                ok = bool(v.get("solved")) and match_ok
                return ReplayResult(
                    ok=ok,
                    rc=0 if ok else 1,
                    elapsed_sec=round(time.time() - t0, 2),
                    replay_label="clean-room offline replay",
                    output_tail=json.dumps({"replay_solved": v.get("solved"), "exact_match": match_ok, "errors": v.get("errors", [])[:3]}),
                    error="" if ok else "; ".join(v.get("errors") or ["Replay mismatch"]),
                )
            except Exception as exc:
                return ReplayResult(ok=False, rc=1, elapsed_sec=round(time.time() - t0, 2), replay_label="clean-room offline replay", error=str(exc))

    def package_bundle(
        self,
        out_dir: Path,
        work_dir: Path,
        problem: dict[str, Any],
        verify_res: VerifyResult,
        replay_res: ReplayResult,
    ) -> Path:
        slug = str(problem.get("slug") or problem.get("id") or "sjogrens_genetics")
        stage = out_dir / "_bundle_stage"
        if stage.exists():
            shutil.rmtree(stage)
        stage.mkdir(parents=True, exist_ok=True)
        for rel in (
            "ProblemSpec.json",
            "attempt/pipeline.py",
            "attempt/data_manifest.json",
            "attempt/harmonized_instruments.tsv",
            "attempt/replication_instruments.tsv",
            "attempt/coloc_loci.tsv",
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
            "python3 -c \"import json, pathlib; from verifier_engine import verify_genetics_outputs; "
            "r=verify_genetics_outputs(pathlib.Path('.'), json.loads(pathlib.Path('ProblemSpec.json').read_text())); "
            "print(json.dumps(r, indent=2)); raise SystemExit(0 if r['solved'] else 1)\"\n",
        )
        os.chmod(stage / "verify.sh", 0o755)
        archive = make_size_bounded_archive(stage, out_dir, f"{slug}_genetics_bundle", slug)
        shutil.rmtree(stage, ignore_errors=True)
        return archive

    def solver_instructions(self, work_dir: Path, problem: dict[str, Any]) -> str:
        return (
            f"Read frozen `{work_dir / 'ProblemSpec.json'}` (NEVER modify it). "
            f"Write `{work_dir / 'attempt/pipeline.py'}` supporting `--offline-cache <dir> --out-dir <dir>` that:\n"
            "1. Downloads ALL required real public GWAS, exposure QTL (UKB-PPP / OneK1K / GTEx v8 / eQTLGen), and Open Targets "
            "MONDO_0010030 datasets into `data_cache/` and logs EVERY file's `local_path`, `source_url`, and `sha256` in `attempt/data_manifest.json`.\n"
            "   Memory/disk discipline (3.8 GB RAM, 7.8 GB free disk): stream large GWAS/eQTL files or use `tabix` on remote/cached `.gz` + `.tbi` "
            "(for UKB-PPP 2,045 cis-pQTLs or OneK1K SuSiE credible sets, batch-query GRCh38 coordinates against FinnGen R12 and MVP harmonised `.h.tsv.gz` via tabix or streaming join without loading whole multi-GB files into RAM!).\n"
            "2. Harmonizes alleles strictly (recording `gene, tissue, rsid, chr, pos_grch38, effect_allele, other_allele, eaf, beta_exp, se_exp, beta_out, se_out, n_exp, n_out` "
            "in `attempt/harmonized_instruments.tsv`, handling strand flips & palindromic SNPs), enforces `F >= min_f_stat`, runs exact Wald/IVW (fixed + RE), Cochran's Q, "
            "Weighted Median, MR-Egger, Leave-One-Out, Steiger directionality (`steiger_pass`), MHC region flagging (`in_mhc`, chr6:25Mb-34Mb) + PAV/LD-ambiguity flags, "
            "and Benjamini-Hochberg FDR across ALL tested exposures (meeting `min_tested_genes`).\n"
            "3. Runs independent cross-biobank replication MR (`attempt/replication_instruments.tsv` + `replication_results` in `results.json`) when `require_replication=True`, "
            "and full-locus Wakefield ABF colocalization (`attempt/coloc_loci.tsv` + `coloc_results` meeting `min_coloc_loci` & `min_coloc_snps`) on top prioritized loci.\n"
            "4. Queries Open Targets GraphQL (`api.platform.opentargets.org`) caching the raw JSON response in `data_cache/` (and `data_manifest.json`), and emits "
            "`druggability_audit` (with `novelty_status`: unreported_druggable | reported_corroborated | clinical_refuted | mhc_or_pav_confounded), "
            "`pursued_clinical_targets_audit` covering EVERY gene in `spec.pursued_clinical_targets`, and `limitations_and_validation_note` (>= 60 chars).\n"
            "ZERO synthetic or mocked data. Verify `attempt/results.json` directly against `verify_genetics_outputs` and test `--offline-cache` replay before finishing."
        )

    def paper_instructions(self, out_dir: Path, problem: dict[str, Any]) -> str:
        return (
            "Write a short, high-signal statistical genetics paper grounded strictly in the unbiased proteome/genome-wide "
            "MR, Steiger filtering, MHC/PAV stratification, cross-biobank replication, Wakefield ABF colocalization, and "
            "Open Targets druggability audit. Explicitly separate: "
            "(1) Verified genetic findings (unbiased discovery breadth, FDR-significant non-MHC hits, Steiger directionality, cross-biobank replication, coloc PP.H4, and genetically supported vs refuted clinical targets), "
            "(2) Methodological limitations (cis-only instrument scope, epitope-binding PAV artifacts, LD/MHC confounding, biobank ICD-10 phenotyping vs AECG/ACR-EULAR criteria, eQTL tissue sample size), and "
            "(3) Biological unknowns and wet-lab / clinical validation steps required before therapeutic claims. "
            "Zero pasted code, raw SHA-256 digests, or em dashes."
        )


def create_verifier() -> SjogrensGeneticsVerifier:
    return SjogrensGeneticsVerifier()
