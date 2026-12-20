"""Rebuild the dyadic m=15 witness. Run the frozen verifier before writing it."""
from fractions import Fraction
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import spec_encoder as verifier

# Position numerators over 128 and individual mass numerators over 128^2.
# Each nonzero entry denotes two atoms, one of each sign.
POSITIONS = (0, 129, 239, 367, 502, 608, 736, 899)
MASSES = (2320, 3089, 2364, 821, 535, 203, 17, 3)
S0 = Fraction(1, 128**2)
T1 = Fraction(1, 2) - S0
M = 15


def measure():
    right = [(Fraction(x, 128), Fraction(w, 128**2))
             for x, w in zip(POSITIONS, MASSES, strict=True)]
    return [(-x, w) for x, w in right[:0:-1]] + right


def split(atoms, lo, hi):
    """Bisect until a centered posterior second moment fits on the cell."""
    ball = verifier.ball
    mid = (lo + hi) / 2
    terms = [(ball(x), ball(w) * ball(-(mid - x)**2 / (4*T1)).exp())
             for x, w in atoms]
    center = (sum(x*p for x, p in terms) / sum(p for _, p in terms)).mid()
    z = verifier.arb(0, 1) * ball((hi - lo) / (4*T1))
    limit = ball(2*T1)
    residual = sum(p * ((x - center)**2 - limit) * ((x - center)*z).exp()
                   for x, p in terms)
    if residual <= 0:
        yield lo, hi
    elif hi - lo < Fraction(1, 2**24):
        raise ValueError(f"Unresolved log-concavity at {mid}")
    else:
        yield from split(atoms, lo, mid)
        yield from split(atoms, mid, hi)


def exact(q):
    return int(q) if q.denominator == 1 else str(q)


def certificate():
    atoms = measure()
    radius, lc_radius = 24, 12
    right = list(split(atoms, Fraction(0), Fraction(lc_radius)))
    cells = [(-hi, -lo) for lo, hi in reversed(right)] + right
    return dict(
        atoms=[[exact(x), exact(w)] for x, w in atoms],
        t1=exact(T1), s0=exact(S0), m=M,
        X=radius, boxes=[[[i, i+1]] for i in range(-radius, radius)],
        lc_mode="arb_interval_cover_with_tail", X_lc=lc_radius,
        lc_boxes=[[[exact(lo), exact(hi)]] for lo, hi in cells],
    )


def format_data(data):
    fields = []
    for key, value in data.items():
        if isinstance(value, list):
            encoded = "[\n    " + ",\n    ".join(map(json.dumps, value)) + "\n  ]"
        else:
            encoded = json.dumps(value)
        fields.append(f'  "{key}": {encoded}')
    return "{\n" + ",\n".join(fields) + "\n}\n"


if __name__ == "__main__":
    params = verifier.load_spec()
    bits = params["arb_precision_bits"]
    with verifier.ctx.workprec(bits):
        output = format_data(certificate())
    result = verifier.verify(verifier.decode(output), params, bits)
    print(json.dumps(result, sort_keys=True))
    if not result["ok"]:
        raise SystemExit(1)
    (HERE / "boxes.json").write_text(output)
