"""Programmatic verifier asserting figures/fig1 satisfies Statement.lean and Proof.lean predicates."""

import json
import sys
from itertools import combinations, permutations, product
from pathlib import Path
import networkx as nx


FIG_DIR = Path(__file__).resolve().parent
BUNDLE_DIR = FIG_DIR.parent


def find_lean_file(rel: str) -> Path:
    candidates = [
        BUNDLE_DIR / rel,
        BUNDLE_DIR / "lean_src" / rel,
        BUNDLE_DIR / "Problems" / "MetricIsometryBlowup" / rel,
    ]
    for c in candidates:
        if c.exists():
            return c
    raise FileNotFoundError(f"Could not find {rel} in {candidates}")


def main() -> None:
    checks = []

    # 1. Cross-check Lean statement and weighted-product definitions directly on disk
    stmt_text = find_lean_file("Statement.lean").read_text(encoding="utf-8")
    for token in ("def IsPartialIsometry", "def IsWeaklyUltrahomogeneousExtension", "def TargetConjecture"):
        assert token in stmt_text, f"Missing {token} in Statement.lean"
    prod_text = find_lean_file("Lemmas/Product.lean").read_text(encoding="utf-8")
    for token in ("def weighted", "c * M.dist u.1 v.1 + N.dist u.2 v.2", "Equiv.prodCongr g l"):
        assert token in prod_text, f"Missing {token} in Lemmas/Product.lean"
    checks.append("lean_predicates_present")

    # 2. Check manifest and rendered files exist and are non-empty
    manifest = json.loads((FIG_DIR / "figures_manifest.json").read_text(encoding="utf-8"))
    assert len(manifest) == 1 and manifest[0]["id"] == "fig1"
    for key in ("pdf", "png"):
        p = BUNDLE_DIR / manifest[0][key]
        assert p.exists() and p.stat().st_size > 1000, f"Missing or tiny {p}"
    checks.append("manifest_and_files_ok")

    # 3. Load exact plotted figure data
    data = json.loads((FIG_DIR / "figures_data.json").read_text(encoding="utf-8"))
    pts = data["points"]
    assert pts == ["a", "b", "c"], f"Unexpected points: {pts}"
    embed = {k: tuple(v) for k, v in data["embed"].items()}
    prism_vertices = [tuple(v) for v in data["prism_vertices"]]
    assert len(prism_vertices) == 6, f"Expected 6 prism vertices, got {len(prism_vertices)}"
    assert set(embed.values()).issubset(set(prism_vertices))

    # 4. Verify weighted product metric & shortest-path equivalence for concrete R > 1
    for R in (1.01, 1.5, 2.0, 3.7, 100.0, 1e6):
        c1 = 1.0
        c2 = R - 1.0
        assert c1 > 0 and c2 > 0

        # Decomposition d = 1 * delta + (R - 1) * rho
        def delta(x, y):
            return 0.0 if x == y else 1.0

        def rho(x, y):
            return 0.0 if ((x == "c") == (y == "c")) else 1.0

        def d_metric(x, y):
            return c1 * delta(x, y) + c2 * rho(x, y)

        # Verify Ties(d, delta) and Ties(d, rho) as required by Lemmas/Basic.lean
        for x, y, u, v in product(pts, repeat=4):
            if abs(d_metric(x, y) - d_metric(u, v)) < 1e-12:
                assert delta(x, y) == delta(u, v), "delta failed Ties condition"
                assert rho(x, y) == rho(u, v), "rho failed Ties condition"

        # Verify exact target distances (1, R, R)
        assert abs(d_metric("a", "b") - 1.0) < 1e-12
        assert abs(d_metric("a", "c") - R) < 1e-12
        assert abs(d_metric("b", "c") - R) < 1e-12

        # Build plotted weighted prism graph and compare shortest-path distances
        # against Lemmas/Product.lean weighted product metric D(u,v) = 1*d1 + (R-1)*d2
        G = nx.Graph()
        for v in prism_vertices:
            G.add_node(v)
        for e in data["prism_edges"]:
            w = e["coeff_1"] * 1.0 + e["coeff_R_minus_1"] * (R - 1.0)
            G.add_edge(tuple(e["u"]), tuple(e["v"]), weight=w)
        sp = dict(nx.all_pairs_dijkstra_path_length(G, weight="weight"))

        def D_prod(u, v):
            return c1 * (0.0 if u[0] == v[0] else 1.0) + c2 * (0.0 if u[1] == v[1] else 1.0)

        for u, v in product(prism_vertices, repeat=2):
            assert abs(sp[u][v] - D_prod(u, v)) < 1e-9, f"Shortest path != weighted product for R={R}"
        # MetricSpace axioms on prism
        for u in prism_vertices:
            assert D_prod(u, u) == 0.0
        for u, v in product(prism_vertices, repeat=2):
            assert D_prod(u, v) == D_prod(v, u)
            if D_prod(u, v) == 0.0:
                assert u == v
        for u, v, w in product(prism_vertices, repeat=3):
            assert D_prod(u, w) <= D_prod(u, v) + D_prod(v, w) + 1e-12
        # Isometric embedding condition
        for x, y in product(pts, repeat=2):
            assert abs(D_prod(embed[x], embed[y]) - d_metric(x, y)) < 1e-12

        # Exhaustively verify IsWeaklyUltrahomogeneousExtension for ALL subsets A and ALL maps f : Fin 3 -> Fin 3
        actions = [
            {u: (p[u[0]], q[u[1]]) for u in prism_vertices}
            for p in permutations(range(3))
            for q in permutations(range(2))
        ]
        for phi in actions:
            assert set(phi.values()) == set(prism_vertices)
            for u, v in product(prism_vertices, repeat=2):
                assert abs(D_prod(phi[u], phi[v]) - D_prod(u, v)) < 1e-12

        partial_iso_count = 0
        for r in range(len(pts) + 1):
            for A in combinations(pts, r):
                for img in product(pts, repeat=r):
                    f = dict(zip(A, img))
                    is_piso = all(
                        abs(d_metric(f[x], f[y]) - d_metric(x, y)) < 1e-12
                        for x in A
                        for y in A
                    )
                    if is_piso:
                        partial_iso_count += 1
                        assert any(
                            all(phi[embed[x]] == embed[f[x]] for x in A)
                            for phi in actions
                        ), f"Partial isometry {f} on {A} failed to extend for R={R}"
        # Count of partial isometries of (1, R, R): 1 (|A|=0) + 9 (|A|=1) + 10 (|A|=2: 2 at dist 1, 8 at dist R) + 2 (|A|=3) = 22.
        assert partial_iso_count == 1 + 9 + 10 + 2, f"Unexpected partial isometry count: {partial_iso_count}"

    checks.append("weighted_product_ties_and_eppa_verified_six_sampled_R_values")
    print(json.dumps({"ok": True, "checks": checks, "figure_ids": ["fig1"]}))


if __name__ == "__main__":
    main()
