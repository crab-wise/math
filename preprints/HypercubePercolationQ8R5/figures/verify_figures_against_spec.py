#!/usr/bin/env python3
"""Headless, read-only audit of the inline Q8 certificate and figure inventory."""
from hashlib import sha256
import json
from math import comb, isqrt
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PAPER = HERE.parent
WORK = PAPER.parents[1] / "work" / "HypercubePercolationQ8R5"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def checked(path, digest):
    data = path.read_bytes()
    require(sha256(data).hexdigest() == digest, f"changed input {path}")
    return data


def read(path):
    return json.loads(path.read_bytes())


def inventory():
    tex = re.sub(r"(?<!\\)%[^\n]*", "", (PAPER / "main.tex").read_text())
    start, end = r"\begin{document}", r"\end{document}"
    require(tex.count(start) == tex.count(end) == 1, "ambiguous document boundaries")
    body = tex.split(start)[1].split(end)[0]
    includes = re.findall(r"\\includegraphics\*?\s*(?:\[[^]]*\]\s*)?\{([^{}]+)\}", body)
    require(len(includes) == tex.count(r"\includegraphics"), "unresolved graphics command")
    manifest = read(HERE / "figures_manifest.json")
    require(isinstance(manifest, list), "expected a figure list")
    expected = set()
    for entry in manifest:
        name = entry["id"]
        require(re.fullmatch(r"[A-Za-z0-9_-]+", name), "invalid figure id")
        for ext in ("pdf", "png"):
            path = HERE / f"{name}.{ext}"
            require(entry[ext] == path.relative_to(PAPER).as_posix(), f"wrong path for {path.name}")
            require(path.is_file() and not path.is_symlink() and path.stat().st_size > 0,
                    f"missing or empty {path.name}")
        require(entry["pdf"] not in expected, f"duplicate figure {name}")
        expected.add(entry["pdf"])
    require(sorted(includes) == sorted(expected), "manifest and includegraphics disagree")
    # This edition embeds two tabulars. Existence alone cannot certify a new plot.
    require(not expected, f"new graphics need independent content checks: {sorted(expected)}")
    require(not re.search(r"\\(?:begin\{(?:figure\*?|picture|tikzpicture|axis)\}|addplot|includepdf)", body),
            "unexpected plot in paper")
    allowed = {Path(__file__).name, "make_figures.py", "make_figures.py.bak", "figures_manifest.json"}
    for path in HERE.iterdir():
        require(not path.is_symlink(), f"unexpected symlink {path}")
        if path.name == "__pycache__" and path.is_dir():
            require(all(p.is_file() and not p.is_symlink() and p.suffix == ".pyc"
                        for p in path.iterdir()), "unexpected cache entry")
        else:
            require(path.name in allowed and path.is_file(), f"unaudited file {path.name}")
    require(r"\newcommand{\seed}{\textcolor{seed}{\textbf{0}}}" in tex, "wrong seed notation")
    return re.sub(r"\s+", "", body)


def certificate():
    frozen = read(WORK / "FROZEN_MANIFEST.json")
    spec = json.loads(checked(WORK / "ProblemSpec.json", frozen["spec_only_sha256"]))
    encoder = WORK / "spec_encoder.py"
    checked(encoder, spec["frozen_companion_hashes"][encoder.name])
    # The receipt records the outcome but lacks candidate and artifact hashes.
    candidate = json.loads(checked(WORK / "attempt/candidate.json",
        "399650a2db9ce2378a9936548e3d9ef7e953a887e1d28bfc00535425e57d7759"))
    artifact = WORK / candidate["artifact"]
    witness = json.loads(checked(artifact,
        "23d980470c7e931ee0197d6d6d7e5f8c960f8b7a5aa4a80c69486d89ed889e91"))
    receipt = read(WORK / "last_verify.json")
    require(spec["slug"] == WORK.name and candidate["problem_id"] == spec["id"]
            and candidate["verifier_mode"] == spec["verifier_mode"] == "sat_lrat"
            and candidate["status"] == "sat" and receipt["solved"] is True
            and receipt["spec_sha256_ok"] is True
            and receipt["actual_spec_sha256"] == frozen["combined_sha256"]
            and receipt["metrics"]["verified_bound_gap"] == "0", "wrong certificate or receipt")
    result = json.loads(subprocess.check_output(
        [sys.executable, "-B", encoder, "--check-witness", artifact], cwd=WORK, timeout=60))
    require(result["valid"] is True and result == receipt["metrics"]["witness_check"],
            "frozen SAT checker disagrees with receipt")
    require(witness == read(WORK / "compute/witness.json"), "inconsistent witness copies")
    return spec["spec_params"], candidate, witness["seeds"]


def neighbors(v, d):
    return {v ^ (1 << i) for i in range(d)}


def replay(d, r, seeds):
    """Take a snapshot of the infected set before each simultaneous update."""
    vertices = set(range(1 << d))
    infected = set(seeds)
    require(all(type(v) is int for v in seeds) and len(seeds) == len(infected)
            and infected <= vertices, f"invalid Q{d} seeds")
    graph = [neighbors(v, d) for v in range(1 << d)]
    times = [0] * len(vertices)
    t = 0
    while infected != vertices:
        wave = {v for v in vertices - infected if len(graph[v] & infected) >= r}
        require(wave, f"Q{d} stalled after round {t}")
        t += 1
        for v in wave:
            times[v] = t
        infected.update(wave)
    return times


def check_helper(d, r, times):
    # Run only the inspected computation helper, solely as the subject of a test.
    # Its output never supplies reference data for the paper.
    path = HERE / "make_figures.py"
    digest = "cf9315624cf680c6b74d54deed2bb02f0f7aaf92b52ee312c5f0a7b2a22d12e8"
    checked(path, digest)
    if (HERE / "make_figures.py.bak").exists():
        checked(HERE / "make_figures.py.bak", digest)
    os.environ["MPLBACKEND"] = "Agg"
    helper = runpy.run_path(str(path))
    dim, threshold, data = helper["certificate"]()
    require((dim, threshold, data.tolist()) == (d, r, times), "helper certificate mismatch")
    bounds = helper["comparison"](dim, threshold, data)
    # Other dimensions are unplotted constructions, outside the Q8 certificate.
    require(set(bounds) == set(range(r, 13)), "unexpected comparison dimensions")
    for k, pair in bounds.items():
        run = times
        if k != d:
            seeds = helper["comparison_seeds"](k, r)
            run = replay(k, r, seeds)
            require(helper["replay"](k, r, seeds).tolist() == run, f"Q{k} replay mismatch")
        numerator = sum(max(0, r - v.bit_count()) for v in range(1 << k))
        lower = (numerator + r - 1) // r
        upper = run.count(0)
        require(pair == (lower, upper) and lower <= upper, f"wrong Q{k} bounds")
