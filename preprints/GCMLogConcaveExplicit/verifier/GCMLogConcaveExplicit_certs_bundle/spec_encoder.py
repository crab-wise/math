#!/usr/bin/env python3
"""Verify a heat-smoothed atomic GCM certificate with python-flint.

Example boxes.json for a single Gaussian (fails the strict sign test)

{"atoms":[{"a":0,"w":1}], "t1":"1/3", "s0":"2/3", "m":6,
 "X":16, "boxes":[[[-16,0]],{"bounds":[[0,16]]}],
 "lc_mode":"exact_rational_popoviciu"}

Atoms may also be [position, weight] pairs. Use integers or "p/q" strings
(including dyadics), with a JSON integer for m. Each box has one coordinate.
The spellings t_1 and s_0 are also accepted. In place of the default
Popoviciu test, set lc_mode to "arb_interval_cover_with_tail" and supply
X_lc and lc_boxes in the same format as X and boxes. Both partitions must
cover their respective symmetric intervals exactly, with disjoint interiors.

certified_bound is a dyadic lower bound on -(-1)^m H_nu^(m)(s0). A positive
lower bound and global log-concavity are both required. No prior explicit
order is recorded, so every certified order above or at the minimum counts.
ASTRA_ARB_PREC sets the working precision (default 128 bits). Successful
checks below the frozen precision are repeated at the frozen precision.
"""

import argparse
import json
import os
import re
from dataclasses import dataclass, replace
from fractions import Fraction
from math import factorial
from pathlib import Path

from flint import acb, arb, ctx, fmpq

Atoms = tuple[tuple[Fraction, Fraction], ...]
Partition = tuple[tuple[Fraction, Fraction], ...]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def reject_number(token):
    raise ValueError(f"JSON floats and nonfinite constants are forbidden: {token}")


def unique_keys(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"duplicate JSON key: {key}")
        result[key] = value
    return result


def decode(text):
    return json.loads(text, parse_float=reject_number, parse_constant=reject_number,
                      object_pairs_hook=unique_keys)


def read_json(path: Path):
    return decode(path.read_text(encoding="utf-8"))


def load_spec() -> dict:
    spec = read_json(Path(__file__).resolve().with_name("ProblemSpec.json"))
    p = spec["spec_params"]
    require(spec["verifier_mode"] == "arb_enclosure"
            and spec["allow_counterexample"] is True and spec["prior_record"] == ""
            and p["problem_kind"] == "gcm_log_concave_counterexample"
            and p["measure_family"] == "heat_smoothed_finite_atomic_rational"
            and p["required_sign_condition"] == "((-1)**m) * H_nu_deriv_m(s_0) < 0"
            and p["tail_bound_method"] == "hermite_bell_gaussian_tail_eqs_5_12_arXiv_2605_11656"
            and p["log_concavity_modes"] == ["exact_rational_popoviciu", "arb_interval_cover_with_tail"]
            and p["allow_floats_in_input"] is False, "unsupported frozen specification")
    for key in ("min_derivative_order", "target_optimal_order", "arb_precision_bits"):
        require(type(p[key]) is int and p[key] >= 2, f"invalid spec parameter {key}")
    require(p["target_optimal_order"] == p["min_derivative_order"], "unexpected order target")
    return p


def rational(value) -> Fraction:
    if type(value) is int:
        return Fraction(value)
    match = isinstance(value, str) and re.fullmatch(
        r"\s*([+-]?[0-9]+)(?:\s*/\s*([+-]?[0-9]+))?\s*", value)
    require(match, "expected an integer or rational p/q")
    den = int(match[2] or 1)
    require(den != 0, "zero denominator")
    return Fraction(int(match[1]), den)


def ball(q: Fraction) -> arb:
    return arb(fmpq(q.numerator, q.denominator))


def partition(boxes, radius: Fraction, label: str) -> Partition:
    """Check the full partition in Q before any endpoints are rounded."""
    require(radius > 0, f"{label} radius must be positive")
    require(isinstance(boxes, list) and boxes, f"missing or empty {label}")
    cells = []
    for i, box in enumerate(boxes):
        if isinstance(box, dict):
            require(set(box) == {"bounds"}, f"expected bounds in {label}[{i}]")
            box = box["bounds"]
        require(isinstance(box, list) and len(box) == 1
                and isinstance(box[0], list) and len(box[0]) == 2,
                f"{label}[{i}] must be [[lo, hi]]")
        lo, hi = map(rational, box[0])
        require(-radius <= lo < hi <= radius, f"invalid interval in {label}[{i}]")
        cells.append((lo, hi))
    cells.sort()
    cursor = -radius
    for lo, hi in cells:
        require(lo == cursor, f"gap or overlap in {label} at {cursor}")
        cursor = hi
    require(cursor == radius, f"incomplete {label} coverage")
    return tuple(cells)


@dataclass(frozen=True)
class Witness:
    atoms: Atoms
    t1: Fraction
    s0: Fraction
    m: int
    radius: Fraction
    cells: Partition
    lc_cells: Partition


def parse_witness(data, params: dict) -> Witness:
    require(isinstance(data, dict), "expected a JSON object")
    data = data.copy()
    for name, alias in (("t1", "t_1"), ("s0", "s_0")):
        if alias in data:
            require(name not in data, f"ambiguous time parameter {name}")
            data[name] = data.pop(alias)
    required = {"atoms", "t1", "s0", "m", "X", "boxes"}
    require(required <= data.keys(), "expected atoms, t1, s0, m, X and boxes")
    popoviciu, interval = params["log_concavity_modes"]
    mode = data.get("lc_mode", popoviciu)
    require(mode in (popoviciu, interval), "unsupported lc_mode")
    lc_cells = ()
    if mode == interval:
        required.update(("X_lc", "lc_boxes"))
        require(required <= data.keys(), "interval mode requires X_lc and lc_boxes")
        lc_cells = partition(data["lc_boxes"], rational(data["X_lc"]), "lc_boxes")
    require(data.keys() <= required | {"lc_mode"}, "unexpected witness fields")
    m = data["m"]
    minimum = params["min_derivative_order"]
    require(type(m) is int and m >= minimum, f"m must be an integer >= {minimum}")
    t1, s0 = rational(data["t1"]), rational(data["s0"])
    require(t1 > 0 and s0 > 0, "t1 and s0 must be positive")
    require(isinstance(data["atoms"], list) and data["atoms"], "empty or missing atom list")
    weights = {}
    for item in data["atoms"]:
        if isinstance(item, dict) and set(item) == {"a", "w"}:
            item = [item["a"], item["w"]]
        require(isinstance(item, list) and len(item) == 2, "expected atom [a,w] or {a,w}")
        a, w = map(rational, item)
        require(w > 0, "every atom must have positive weight")
        weights[a] = weights.get(a, 0) + w
    require(sum(weights.values()) == 1, "atom weights must sum to one")
    radius = rational(data["X"])
    cells = partition(data["boxes"], radius, "boxes")
    return Witness(tuple(sorted(weights.items())), t1, s0, m, radius, cells, lc_cells)


def certify_log_concavity(w: Witness) -> None:
    """Prove Var(a | x) <= 2 t1 for every real x."""
    atoms, t = w.atoms, w.t1
    left, right = atoms[0][0], atoms[-1][0]
    if not w.lc_cells:
        require((right - left)**2 <= 8*t, "Popoviciu diameter test failed")
        return

    # Var(a) <= E[(a-c)^2]. For c the rightmost atom, that expectation
    # decreases with x since its derivative is Cov((a-c)^2, a)/(2t) <= 0.
    # At the leftmost atom the covariance has the opposite sign. Thus each
    # endpoint test bounds the entire corresponding infinite half-line.
    limit = ball(2*t)
    for x, c in ((w.lc_cells[0][0], left), (w.lc_cells[-1][1], right)):
        residual = arb(0)
        for a, weight in atoms:
            exponent = ((x-c)**2 - (x-a)**2) / (4*t)
            residual += ball(weight * ((a-c)**2 - 2*t)) * ball(exponent).exp()
        require(residual.is_finite() and residual <= 0,
                f"posterior variance tail test failed at {x}")

    for lo, hi in w.lc_cells:
        mid = (lo+hi)/2
        # Center positions at 'left' to avoid losing small separations.
        base = min((mid-a)**2 for a, _ in atoms)
        terms = [(ball(a-left), ball(weight)*ball((base-(mid-a)**2)/(4*t)).exp())
                 for a, weight in atoms]
        # Any fixed c suffices. This midpoint just tightens the bound.
        c = (sum(a*p for a, p in terms) / sum(p for _, p in terms)).mid()
        # With z=(x-mid)/(2t), the posterior masses are proportional to
        # p_i * exp(z*(a_i-c)). Check the unnormalized inequality.
        z = arb(0, 1) * ball((hi-lo)/(4*t))
        residual = arb(0)
        for a, p in terms:
            d = a-c
            residual += p * (d*d-limit) * (z*d).exp()
        require(residual.is_finite() and residual <= 0,
                f"posterior variance not certified on [{lo},{hi}]")


# Gu & Sellke, https://arxiv.org/pdf/2605.11656v1, (4)-(12), generalized
# to arbitrary m. Scale each nth derivative by t^n/n! throughout. This
# removes binomial coefficients from products and keeps the integral small.
def hermite(y, m: int, majorant=False):
    """H_{2n}(sqrt(y))/(4^n n!) or upper bounds using triangle inequalities."""
    sign = 1 if majorant else -1
    prev, cur = arb(0), arb(1)
    yield cur
    for n in range(m):
        nxt = ((2*y + sign*(4*n+1))*cur + sign*(2*n-1)*prev) / (2*(n+1))
        prev, cur = cur, nxt
        yield cur


def bell_product(k, log_g, majorant=False):
    """Scaled log derivatives from g' = g (log g)', then (g log g)^(m)/g."""
    m = len(k)-1
    ell = [log_g, k[1]]
    for n in range(2, m+1):
        cross = sum(r*ell[r]*k[n-r] for r in range(1, n)) / n
        ell.append(k[n] + cross if majorant else k[n] - cross)
    return sum(k[m-r]*ell[r] for r in range(m+1))


def integrate_cell(atoms: Atoms, t: Fraction, m: int, lo: Fraction, hi: Fraction) -> arb:
    """Integrate over an exact rational panel via the fixed path [-1,1]."""
    mid = (lo+hi)/2
    half = ball((hi-lo)/2)
    ref = min((a for a, _ in atoms), key=lambda a: abs(mid-a))
    offset = ball(mid-ref)
    inv = ball(1/(4*t))
    norm = (arb.pi()*ball(4*t)).rsqrt()
    log_norm = norm.log()
    # Factor out one Gaussian. The remaining exponential sum S has affine
    # exponents, which avoids branch problems from taking log of the Gaussian.
    terms = []
    for a, weight in atoms:
        ratio = ((mid-ref)**2 - (mid-a)**2)/(4*t)
        terms.append((ball(mid-a), ball(weight)*ball(ratio).exp(), ball((a-ref)/(2*t))))

    def integrand(u, analytic):
        z = half*u
        masses = [p*(slope*z).exp() for _, p, slope in terms]
        total = sum(masses)
        # Reject complex evaluation regions crossing a zero or the log cut.
        # Acb can then subdivide the path without assuming analyticity there.
        log_sum = total.log(analytic=analytic)
        if not log_sum.is_finite() or total.contains(0):
            return acb("nan")
        k = [acb(0) for _ in range(m+1)]
        for (delta, _, _), mass in zip(terms, masses):
            d = delta+z
            for n, h in enumerate(hermite(d*d*inv, m)):
                k[n] += mass*h
        k = [acb(1)] + [v/total for v in k[1:]]
        d = offset+z
        exponent = -d*d*inv
        log_g = log_norm + exponent + log_sum
        return half*norm*exponent.exp()*total*bell_product(k, log_g)

    integral = acb.integral(integrand, -1, 1)
    require(integral.is_finite() and integral.imag.contains(0),
            f"Acb integration inconclusive on [{lo},{hi}]")
    return integral.real


def gaussian_tail(atoms: Atoms, t: Fraction, m: int, radius: Fraction) -> arb:
    """Bound both omitted tails of the scaled derivative by Gaussian moments."""
    a = max(abs(x) for x, _ in atoms)
    start = max(radius, a)
    length = start+a
    # v = max(1, (|x|+a)/length). Each |x-a_i| <= length*v. The
    # triangle inequality gives |scaled K_n| <= k[n]*v^(2n), since
    # K_n is a posterior average. Bell gives the same powers for L_n,
    # n>=1. For L_0, norm*exp(-length^2*v^2/(4t)) <= g <= norm.
    norm = (arb.pi()*ball(4*t)).rsqrt()
    y = ball(length**2/(4*t))
    k = list(hermite(y, m, majorant=True))
    q = bell_product(k, abs(norm.log()) + y, majorant=True)
    degree = 2*m+2

    # Thus |scaled G_m| <= g*q*v^degree. For |x| >= start, put u=|x|-a
    # and b=start-a. Bound g by norm*exp(-u^2/(4t)). Compute both tails
    # together via J_n = 2*norm * integral_b^inf v^n exp(-u^2/(4t)) du.
    # Write v=(u+2a)/length and integrate the u term by parts. At u=b,
    # v=1, so every boundary term is the same. J_0 is an erfc.
    b = start-a
    boundary = norm * ball(4*t/length) * ball(-b*b/(4*t)).exp()
    shift = ball(2*a/length)
    scale = ball(2*t/length**2)
    prev = arb(0)
    moment = (ball(b)/ball(4*t).sqrt()).erfc()
    for n in range(1, degree+1):
        prev, moment = moment, shift*moment + boundary + (n-1)*scale*prev
    # On radius <= |x| <= start we only need g <= norm and v = 1.
    bound = q*(2*norm*ball(start-radius) + moment)
    require(bound.is_finite() and bound.upper() > 0, "nonfinite Gaussian tail bound")
    return bound.upper()


def finite_part(w: Witness, t: Fraction) -> arb:
    """Reuse mirrored panels only when the exact measure is reflection invariant."""
    symmetric = w.atoms == tuple((-a, p) for a, p in reversed(w.atoms))
    cells = set(w.cells)
    total = arb(0)
    for lo, hi in w.cells:
        paired = symmetric and (-hi, -lo) in cells and lo != -hi
        if paired and lo < -hi:
            continue
        value = integrate_cell(w.atoms, t, w.m, lo, hi)
        total += 2*value if paired else value
    return total


def violation_margin(w: Witness) -> arb:
    """Enclose -(-1)^m H_mu^(m)(t1+s0), restoring the derivative scale."""
    t = w.t1+w.s0
    tail = gaussian_tail(w.atoms, t, w.m, w.radius)
    finite = finite_part(w, t)
    scaled = (-1)**(w.m+1)*finite + arb(0, tail)
    margin = scaled * ball(factorial(w.m)/t**w.m)
    require(margin.is_finite(), "nonfinite derivative enclosure")
    return margin


def result(ok, reason, bound=""):
    return {"ok": ok, "strictly_beats_record": ok, "certified_bound": bound, "reason": reason}


def verdict(margin: arb, order: int) -> dict:
    require(margin.is_finite(), "nonfinite margin")
    lower = margin.lower()
    mantissa, exponent = lower.man_exp()
    # Avoid expanding an arbitrarily large power of two just to print it.
    bound = str(lower.fmpq()) if abs(exponent) < 4096 else f"{mantissa}*2^{exponent}"
    if lower > 0:
        return result(True, f"global log-concavity and strict GCM violation at m={order}", bound)
    return result(False, f"strict negativity of (-1)^m H^(m) not certified at m={order}", bound)


def verify(data, params: dict, bits: int) -> dict:
    witness = parse_witness(data, params)
    # Respect the requested initial precision. A successful lower-precision
    # run must also pass at the frozen certification precision.
    frozen = params["arb_precision_bits"]
    for precision in (bits, frozen) if bits < frozen else (bits,):
        with ctx.workprec(precision):
            certify_log_concavity(witness)
            answer = verdict(violation_margin(witness), witness.m)
            if not answer["ok"]:
                return answer
    return answer


def expect_rejection(func, *args):
    try:
        func(*args)
    except ValueError:
        return
    raise AssertionError(f"{func.__name__} accepted an invalid test case")


def check_inputs(data, params):
    for token in ("1.0", "1e2", "NaN", "Infinity", "-Infinity"):
        expect_rejection(decode, '{"nested":[' + token + ']}')
    expect_rejection(decode, '{"m":6,"m":7}')
    m = params["min_derivative_order"]
    aliases = data.copy()
    aliases["t_1"] = aliases.pop("t1")
    aliases["s_0"] = aliases.pop("s0")
    require(parse_witness(aliases, params) == parse_witness(data, params),
            "inconsistent time aliases")
    for change in ({"m": m-1}, {"m": True}, {"t1": 0}, {"s0": "-1/2"},
                   {"t_1": 1}, {"lc_mode": "skip"}, {"atoms": [[0, 1], [1, 0]]},
                   {"s0": "1.5"}, {"X": "1/0"}, {"atoms": []}, {"atoms": [[0, 2]]},
                   {"atoms": [[0, 2], [1, -1]]}, {"atoms": [[False, 1]]},
                   {"boxes": []}, {"boxes": [[[-16, 1]], [[0, 16]]]},
                   {"boxes": [[[-16, -1]], [[0, 2]], [[1, 16]]]},
                   {"boxes": [[[-16, 0]], [[0, 0]], [[0, 16]]]},
                   {"boxes": [[[-16, 0]], [["1/1024", 16]]]}, {"boxes": [[[-16, 15]]]},
                   {"boxes": [[[-16, 16], [0, 1]]]}, {"ok": True}):
        expect_rejection(parse_witness, {**data, **change}, params)


def check_log_concavity(data, params):
    pop, interval = params["log_concavity_modes"]
    pair = dict(data, atoms=[[-1, "1/2"], [1, "1/2"]], lc_mode=pop)
    certify_log_concavity(parse_witness(dict(pair, t1="1/2"), params))
    expect_rejection(certify_log_concavity, parse_witness(pair, params))
    cover = dict(pair, lc_mode=interval, X_lc=4, lc_boxes=[[[i, i+1]] for i in range(-4, 4)])
    expect_rejection(certify_log_concavity, parse_witness(cover, params))
    triple = dict(cover, atoms=[[-1, "1/4"], [0, "1/2"], [1, "1/4"]])
    certify_log_concavity(parse_witness(triple, params))
    expect_rejection(parse_witness, dict(triple, lc_boxes=cover["lc_boxes"][1:]), params)
    short = dict(triple, X_lc="1/16", lc_boxes=[[["-1/16", "1/16"]]])
    expect_rejection(certify_log_concavity, parse_witness(short, params))


def self_check(params):
    m = params["min_derivative_order"]
    data = {"atoms": [{"a": "2/5", "w": 1}], "t1": "1/3", "s0": "1/6", "m": m,
            "X": 16, "boxes": [{"bounds": [["-1/3", 16]]}, [[-16, "-1/3"]]]}
    check_inputs(data, params)
    check_log_concavity(data, params)

    # For one atom H(t) = constant - log(t)/2, independent of the center.
    for order in (m, m+1):
        w = parse_witness(dict(data, m=order), params)
        margin = violation_margin(w)
        exact = -factorial(order-1)/(2*(w.t1+w.s0)**order)
        require(margin < 0 and margin.contains(ball(exact)), "Gaussian derivative test failed")
    require(not verify(data, params, ctx.prec)["ok"], "accepted a Gaussian")
    # This Gaussian would spuriously pass at order six if the integral
    # were truncated to [-1,1] without accounting for the omitted tails.
    truncated = dict(data, atoms=[["3/2", 1]], X=1, boxes=[[[-1, 1]]])
    tiny = parse_witness(truncated, params)
    require(finite_part(tiny, tiny.t1+tiny.s0) < 0, "unexpected truncated integral")
    require(not verify(truncated, params, ctx.prec)["ok"], "ignored Gaussian tails")
    expect_rejection(verdict, arb("nan"), m)
    for inconclusive in (arb(0), arb(1, 2), arb(-1)):
        require(not verdict(inconclusive, m)["ok"], "accepted non-strict sign")

    # Positive sign-control from Gu & Sellke, Proposition 1. It must pass
    # the derivative test alone, but cannot be a log-concave witness.
    atoms = [[0, "2/1000"]]
    for j, c in enumerate((34, 93, 134, 123, 75, 31, 8, 1)):
        for side in (-1, 1):
            atoms.append([f"{side*(9+5*j)}/5", f"{c}/1000"])
    control = dict(data, atoms=atoms, t1="1/6", X=25, boxes=[[[-25, 0]], [[0, 25]]])
    expect_rejection(parse_witness, dict(control, m=5), params)
    w = parse_witness(control, params)
    expect_rejection(certify_log_concavity, w)
    margin = violation_margin(replace(w, m=5))
    require(36 < 100*margin < 37, "fifth derivative sign-control failed")
    positive = verdict(arb(2, 1), m)
    require(positive["ok"] and positive["strictly_beats_record"]
            and 0 < rational(positive["certified_bound"]) <= 1, "positive margin test failed")


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    flags = parser.add_mutually_exclusive_group(required=True)
    flags.add_argument("--verify-arb", type=Path, metavar="boxes.json")
    flags.add_argument("--self-check", action="store_true")
    args = parser.parse_args()
    try:
        params = load_spec()
        if args.self_check:
            with ctx.workprec(params["arb_precision_bits"]):
                self_check(params)
            answer = {"ok": True, "reason": "all self-checks passed"}
        else:
            bits = int(os.environ.get("ASTRA_ARB_PREC", "128"))
            require(bits >= 2, "ASTRA_ARB_PREC must be at least 2 bits")
            answer = verify(read_json(args.verify_arb), params, bits)
    except Exception as exc:
        answer = result(False, str(exc) or type(exc).__name__)
    print(json.dumps(answer, sort_keys=True, allow_nan=False))
    return 0 if answer["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
