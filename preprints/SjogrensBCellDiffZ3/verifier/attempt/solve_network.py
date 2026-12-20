"""Run with Python 3.10+ and z3-solver to regenerate certificate.json."""

import ast
import hashlib
import json
from dataclasses import dataclass
from itertools import combinations, product
from pathlib import Path

import z3


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SPEC_SHA256 = "d3c50b6aae4e3084a4f18514a11bf7247c4566abe8d9e0c7c37a459b960db53a"


def read_frozen(path, digest):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"Unexpected SHA-256 for {path.name}")
    return data.decode("utf-8")


def parse(expression):
    # The frozen grammar has only identifiers, parentheses, !, & and |.
    return ast.parse(expression.strip().replace("!", "~"), mode="eval").body


def kleene(tree, state):
    """Return (definitely false, definitely true) using Boolean or Z3 rails."""
    match tree:
        case ast.Name(id=name):
            return state[name]
        case ast.UnaryOp(op=ast.Invert(), operand=child):
            zero, one = kleene(child, state)
            return one, zero
        case ast.BinOp(left=a, op=op, right=b):
            a0, a1 = kleene(a, state)
            b0, b1 = kleene(b, state)
            if isinstance(op, ast.BitAnd):
                return a0 | b0, a1 & b1
            if isinstance(op, ast.BitOr):
                return a0 & b0, a1 | b1
    raise ValueError(f"Unsupported expression {ast.dump(tree)}")


def check_sat(solver, *assumptions):
    result = solver.check(*assumptions)
    if result == z3.unknown:
        raise RuntimeError(solver.reason_unknown())
    return result == z3.sat


@dataclass
class Result:
    points: list[dict[str, int]]
    pathogenic: int
    healthy: int


class Network:
    def __init__(self, spec):
        raw = read_frozen(ROOT / spec["model_bnet_file"], spec["model_bnet_sha256"])
        self.rules = {}
        for line in raw.splitlines()[1:]:
            name, expr = line.split(",", 1)
            self.rules[name.strip()] = parse(expr)
        self.inputs = spec["fixed_inputs"]
        if set(self.rules) != set(spec["internal_vars"]) or set(self.inputs) != set(spec["input_vars"]):
            raise ValueError("Model variables disagree with the spec")
        self.pathogenic = parse(spec["pathogenic_predicate"])
        self.healthy = parse(spec["healthy_predicate"])
        names = spec["internal_vars"] + spec["input_vars"]
        self.bits = {v: (z3.Bool(v + "_0"), z3.Bool(v + "_1")) for v in names}
        # Neither bit set means '*'. Both bits set would describe an empty box.
        self.consistent = z3.And([z3.Not(zero & one) for zero, one in self.bits.values()])
        self.total = z3.And([zero | one for zero, one in self.bits.values()])
        self.closure = {}
        for v, tree in self.rules.items():
            out = kleene(tree, self.bits)
            self.closure[v] = z3.And([z3.Implies(self.bits[v][b], out[b]) for b in (0, 1)])

    def update(self, state, pins):
        nxt = {v: kleene(rule, state) for v, rule in self.rules.items()}
        nxt.update({v: (b == 0, b == 1) for v, b in pins.items()})
        return nxt

    def solve(self, clamps):
        pins = self.inputs | clamps
        solver = z3.Solver()
        solver.add(self.consistent)
        for v, bits in self.bits.items():
            # A constant rule allows either '*' or the constant in a closed box.
            solver.add(z3.Not(bits[1 - pins[v]]) if v in pins else self.closure[v])

        points = []
        pathogenic = healthy = 0
        while check_sat(solver, self.total):
            model = solver.model()
            point = {v: int(z3.is_true(model[one])) for v, (_, one) in self.bits.items()}
            state = {v: (b == 0, b == 1) for v, b in point.items()}
            if self.update(state, pins) != state:
                raise RuntimeError(f"Invalid fixed point for {clamps}")
            points.append(point)
            pathogenic += kleene(self.pathogenic, state)[1]
            healthy += kleene(self.healthy, state)[1]
            # Exclude every box containing this point. On total boxes this
            # blocks only the point itself, so no other fixed point is lost.
            solver.add(z3.Or([self.bits[v][1 - b] for v, b in point.items()]))

        # Drop totality. UNSAT proves every closed box contains a singleton
        # fixed point. These singletons are therefore exactly the minimal traps.
        if check_sat(solver):
            raise RuntimeError(f"Uncovered Kleene trap for {clamps}: {solver.model()}")
        points.sort(key=lambda p: tuple(p.values()))
        result = Result(points, pathogenic, healthy)
        if not pathogenic:
            self.check_forced_values(pins, result)
        return result

    def check_forced_values(self, pins, result):
        """Also certify elimination beyond minimal boxes by constant propagation."""
        # From all '*', each round fixes only values forced by previous rounds.
        # They eventually hold under synchronous or fair single-node updates.
        box = dict.fromkeys(self.bits, (False, False))
        while (nxt := self.update(box, pins)) != box:
            box = nxt
        if not kleene(self.pathogenic, box)[0]:
            raise RuntimeError(f"Pathogenicity not forced off for {pins}")
        if not result.healthy and not kleene(self.healthy, box)[0]:
            raise RuntimeError(f"Absence of healthy states not forced for {pins}")


def search(spec):
    network = Network(spec)
    targets = {t["node"]: t["allowed_values"] for t in spec["candidate_drug_targets"]}
    cases = {}
    # Choose distinct nodes before assigning signs. Include the empty subset.
    for k in range(spec["max_mis_size"] + 1):
        for nodes in combinations(targets, k):
            for values in product(*(targets[v] for v in nodes)):
                clamps = dict(zip(nodes, values))
                cases[frozenset(clamps.items())] = network.solve(clamps)
    successes = [
        key for key, r in cases.items()
        if r.points and r.pathogenic == 0 and (r.healthy or not spec["require_healthy_preservation"])
    ]
    # Compare with every successful strict subset without assuming monotonicity.
    minimal = [key for key in successes if not any(other < key for other in successes)]
    print(f"{len(cases)} cases, {sum(len(r.points) for r in cases.values())} fixed points, "
          f"{len(successes)} successes, {len(minimal)} minimal sets")
    return cases, minimal


def explain(clamps, result):
    effects = {
        "v_CD40": "CD40=0 removes NF_kB input to AID. STAT6 is already off.",
        "v_NF_kB": "NF_kB=0 leaves AID without an activator because STAT6 is off.",
        "v_AID": "AID=0 directly excludes the AID-positive phenotype.",
        "v_Pax5": "Pax5=1 both represses Blimp1 and prevents XBP1 expression.",
        "v_BCR": "BCR=0 turns off ERK, allowing Pax5 to stay on.",
        "v_ERK": "ERK=0 removes an inhibitory input to Pax5.",
        "v_Blimp1": "Blimp1=0 also forces XBP1 off.",
        "v_Bcl6": "Bcl6=1 blocks every activation term for Blimp1, keeping XBP1 off.",
        "v_Bach2": "Bach2=1 blocks every activation term for Blimp1, keeping XBP1 off.",
    }
    mechanism = " ".join(text for node, text in effects.items() if node in clamps)
    return (f"{mechanism} Healthy trap count = {result.healthy}. No pathogenic trap remains. "
            "Every proper subset leaves a pathogenic trap or loses all healthy traps.")


def clinical_audit(spec, cases):
    baseline = cases[frozenset()].pathogenic
    notes = {
        (("v_CD40", 0),): (
            "CD40 loss turns off NF_kB. AID was already off. BCR keeps ERK active, "
            "which suppresses Pax5 and Bcl6. Bach2 consequently stays off, leaving "
            "Blimp1 and XBP1 on in the sole fixed point."
        ),
        (("v_BCR", 0),): (
            "ERK turns off, but STAT3 and Irf4 sustain the plasma state. A second "
            "fixed point has Pax5=1 and Blimp1=XBP1=0. CD40 drives NF_kB and hence "
            "AID there, so this state satisfies both predicates."
        ),
        (("v_IL_21R", 0),): (
            "IL_21R loss removes STAT3 activation. ERK still represses Pax5 and Bcl6 "
            "and activates Blimp1 independently of STAT3. Irf4 remains active."
        ),
        (("v_BCR", 0), ("v_CD40", 0)): (
            "With ERK and NF_kB off, AID is off and three Pax5-positive states are "
            "possible. In a fourth state Pax5, Bach2 and Bcl6 are off, STAT3 drives "
            "Blimp1, and Blimp1 maintains Irf4 and XBP1. Elimination fails."
        ),
    }
    downstream = {"v_BCR": "v_ERK", "v_IL_21R": "v_STAT3"}
    audit = []
    for test in spec["clinical_perturbations"]:
        clamps = test["target_clamps"]
        row = cases[frozenset(clamps.items())]
        note = notes[tuple(sorted(clamps.items()))]
        if len(clamps) == 1 and (node := next(iter(clamps))) in downstream:
            target = downstream[node]
            alt = cases[frozenset([(target, 0)])]
            note += (f" Clamping {target[2:]}=0 alone gives {alt.pathogenic} pathogenic "
                     f"and {alt.healthy} healthy traps.")
        matches = {
            "reduces_pathogenic": row.pathogenic < baseline,
            "eliminates_pathogenic": row.pathogenic == 0,
        }[test["published_clinical_effect"]]
        audit.append({
            "name": test["name"],
            "target_clamps": clamps,
            "post_pathogenic_mts": row.pathogenic,
            "post_healthy_mts": row.healthy,
            "verdict": "MATCH" if matches else "CONTRADICTION",
            "mechanistic_note": note,
        })
    return audit


ANALYSIS = (
    "The baseline has one pathogenic plasma trap and no healthy trap. On total states "
    "the Blimp1 rule simplifies to (STAT3 | ERK | Irf4) & !(Bach2 | Pax5 | Bcl6). "
    "It requires neither CD40 nor NF_kB. Irf4 updates to NF_kB | ((Blimp1 | Irf4) "
    "& !Bcl6), so loss of NF_kB does not break the Blimp1-Irf4 feedback. With Ag on, "
    "BCR drives ERK independently of CD40 and IL_21R. ERK disables both Pax5 and Bcl6, "
    "and Bach2 requires Pax5. This suffices for Blimp1 and thus XBP1 even after either "
    "single blockade. Conversely, ERK loss leaves the IL_21R to STAT3 route intact, "
    "even with CD40 off. With STAT6 off, AID reduces to NF_kB & Pax5 & !Blimp1. "
    "BCR loss alone therefore permits an AID-positive trap that also counts as healthy. "
    "The audit compares absolute numbers of pathogenic minimal traps. These counts "
    "have no weights for cell abundance, basin size or clinical response. "
    "The [iscalimab](https://pubmed.ncbi.nlm.nih.gov/38263652/) and "
    "[dazodalibep](https://pubmed.ncbi.nlm.nih.gov/38839899/) trials assessed disease "
    "activity or symptoms. The BCR clamp is a proxy for BTK inhibition in the "
    "[remibrutinib trial](https://pubmed.ncbi.nlm.nih.gov/37932009/), since BTK is absent "
    "from the rules. The [IL-21 association](https://pubmed.ncbi.nlm.nih.gov/32963045/) "
    "motivates a biological expectation. Dual elimination is a benchmark assumption. "
    "A contradiction here concerns the specified model comparison only."
)


def make_certificate(spec, cases, minimal):
    baseline = cases[frozenset()].points
    interventions = []
    for key in minimal:
        clamps = dict(sorted(key))
        interventions.append({
            "clamps": clamps,
            "size": len(clamps),
            "explanation": explain(clamps, cases[key]),
        })
    return {
        "fixed_points": baseline,
        "minimal_trap_spaces": [
            {"subspace": {v: str(bit) for v, bit in point.items()}} for point in baseline
        ],
        "minimal_intervention_sets": interventions,
        "clinical_audit": clinical_audit(spec, cases),
        "model_contradiction_analysis": ANALYSIS,
    }


if __name__ == "__main__":
    spec = json.loads(read_frozen(ROOT / "ProblemSpec.json", SPEC_SHA256))
    certificate = make_certificate(spec, *search(spec))
    (HERE / "certificate.json").write_text(json.dumps(certificate, indent=2) + "\n", encoding="utf-8")
