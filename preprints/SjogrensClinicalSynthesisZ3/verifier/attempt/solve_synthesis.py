#!/usr/bin/env python3
"""Run with python3 attempt/solve_synthesis.py (requires z3-solver).

All inputs are read relative to this file. The solver projects a Z3 CEGAR
search onto mechanism bits. A second, bit-parallel fixed-point computation
checks the entire projection and evaluates each intervention on every model.

For fixed parameters, rules are increasing in state. In a closed subcube,
iteration from its top descends to a fixed point inside it. Hence every
minimal trap space is a singleton fixed point. The greatest fixed point
decides existence of an increasing endpoint, and the least decides existence
of the decreasing healthy predicate. Clamping preserves these facts.
"""
import ast
import hashlib
import json
from functools import lru_cache
from itertools import combinations
from pathlib import Path

import z3 as z

HERE = Path(__file__).resolve().parent
SPEC = json.loads((HERE.parent / "ProblemSpec.json").read_bytes())
raw = (HERE.parent / SPEC["network_skeleton_file"]).read_bytes()
if hashlib.sha256(raw).hexdigest() != SPEC["network_skeleton_sha256"]:
    raise ValueError("Frozen network digest mismatch")
NET = json.loads(raw)
RULES = NET["rules"]
INPUTS = NET["fixed_inputs"]
IDS = [b["id"] for b in NET["mechanism_bits"]]
TRIALS = SPEC["clinical_trials"]
CANDIDATES = SPEC["combination_candidates"]
BASE = NET["baseline_predicate"]
HEALTH = NET["healthy_predicate"]
E, G = "Systemic_ESSDAI_Activity", "Glandular_Inflammation"
SIZE = 1 << len(IDS)
ALL = (1 << SIZE) - 1


def require(condition, message):
    if not condition:
        raise AssertionError(message)


@lru_cache(None)
def parse(text):
    return ast.parse(text.replace("!", "~"), mode="eval").body


def evaluate(text, env, one):
    """Same Boolean operations on Z3 Booleans or packed truth tables."""
    def visit(t):
        if isinstance(t, ast.Name):
            return env[t.id]
        if isinstance(t, ast.Constant) and t.value in (0, 1):
            return one if t.value else one ^ one
        if isinstance(t, ast.UnaryOp) and isinstance(t.op, ast.Invert):
            return one ^ visit(t.operand)
        if isinstance(t, ast.BinOp):
            if isinstance(t.op, ast.BitAnd):
                return visit(t.left) & visit(t.right)
            if isinstance(t.op, ast.BitOr):
                return visit(t.left) | visit(t.right)
        raise ValueError(text)
    return visit(parse(text))


def check_polarities():
    require(len(RULES) == SPEC["n_nodes"] and len(set(IDS)) == SPEC["n_mechanism_bits"],
            "Network dimensions")
    require(SPEC["require_healthy_preservation"] and HEALTH == "!" + E, "Health convention")
    endpoints = [BASE]
    for t in TRIALS:
        require(t["outcome"] in {"failed_primary", "positive_primary"}, t["name"])
        endpoints.append(t["endpoint_predicate"])
    endpoints.extend(c["target_predicate"] for c in CANDIDATES)
    for text in endpoints:
        require(not any(isinstance(n, ast.UnaryOp) for n in ast.walk(parse(text))), text)
    # Parameter order for the experimental lower bounds reverses bits 10,11.
    reversed_ids = {"m_btk_blocks_fcgr", "m_gc_requires_btk"}
    require(reversed_ids == {IDS[9], IDS[10]}, "Parameter order")
    for text in RULES.values():
        tree = parse(text)
        negative = set()
        for t in ast.walk(tree):
            if isinstance(t, ast.UnaryOp):
                require(isinstance(t.operand, ast.Name) and t.operand.id in reversed_ids, text)
                negative.add(t.operand)
        for t in ast.walk(tree):
            if isinstance(t, ast.Name) and t.id in reversed_ids:
                require(t in negative, text)


def assignment(index):
    return {key: (index >> i) & 1 for i, key in enumerate(IDS)}


def members(mask):
    while mask:
        first = mask & -mask
        yield first.bit_length() - 1
        mask ^= first


def symbols(prefix, names=RULES):
    return {key: z.Bool(prefix + key) for key in names}


def constants(values):
    return {key: z.BoolVal(bool(val)) for key, val in values.items()}


def transition(state, params):
    env = state | constants(INPUTS) | params
    return {key: evaluate(text, env, z.BoolVal(True)) for key, text in RULES.items()}


def satisfiable(solver, *assumptions):
    result = solver.check(*assumptions)
    if result == z.unknown:
        raise RuntimeError(solver.reason_unknown())
    return result == z.sat


def synthesize():
    """One shared parameter vector, independent existential states per context."""
    params = symbols("", IDS)
    master, adversary = z.Solver(), z.Solver()
    x = symbols("counter_")
    update = transition(x, params)
    violations = []

    def require_fp(tag, clamps, predicate):
        state = symbols(tag)
        rhs = transition(state, params) | constants(clamps)
        master.add([v == rhs[key] for key, v in state.items()])
        master.add(evaluate(predicate, state, z.BoolVal(True)))

    require_fp("baseline_", {}, BASE)
    for i, trial in enumerate(TRIALS):
        clamps, endpoint = trial["target_clamps"], trial["endpoint_predicate"]
        if trial["outcome"] == "failed_primary":
            require_fp(f"failed_{i}_", clamps, endpoint)
        else:
            require_fp(f"healthy_{i}_", clamps, HEALTH)
            # Any x <= F(x) with endpoint true grows to a violating fixed
            # point. Conversely every violating fixed point is such an x.
            rhs = update | constants(clamps)
            bad = z.And([z.Implies(v, rhs[k]) for k, v in x.items()] +
                        [evaluate(endpoint, x, z.BoolVal(True))])
            violations.append(bad)
    adversary.add(z.Or(violations))

    accepted = cuts = 0
    while satisfiable(master):
        model = master.model()
        projection = [(p, model.evaluate(p, model_completion=True)) for p in params.values()]
        cube = z.And([p == val for p, val in projection])
        if satisfiable(adversary, cube):
            witness = adversary.model()
            bad = next(b for b in violations if z.is_true(witness.evaluate(b, model_completion=True)))
            fixed_x = [(v, witness.evaluate(v, model_completion=True)) for v in x.values()]
            # Eliminate every parameter vector supporting this same x.
            cut = z.simplify(z.Not(z.substitute(bad, *fixed_x)))
            require(z.is_false(model.evaluate(cut, model_completion=True)), "Ineffective cut")
            master.add(cut)
            cuts += 1
        else:
            index = sum(1 << i for i, (_, val) in enumerate(projection) if z.is_true(val))
            require(not (accepted >> index) & 1, "Duplicate projection")
            accepted |= 1 << index
            master.add(z.Not(cube))  # Never block on auxiliary fixed-point states.
    return accepted, cuts


# Table bit j holds the result for assignment(j). Alternating runs of
# 2**i zeros and 2**i ones form the column for the i-th parameter.
BITS = {key: (ALL // (1 + (1 << (1 << i)))) << (1 << i) for i, key in enumerate(IDS)}
FIXED = BITS | {key: ALL * v for key, v in INPUTS.items()}


def extremum(clamps, top):
    require(clamps.keys() <= RULES.keys() and set(clamps.values()) <= {0, 1}, "Bad clamps")
    locked = {key: v * ALL for key, v in clamps.items()}
    state = dict.fromkeys(RULES, ALL if top else 0) | locked
    for _ in range(len(RULES) + 1):
        env = FIXED | state
        nxt = {k: evaluate(r, env, ALL) for k, r in RULES.items() if k not in locked} | locked
        if nxt == state:
            return state
        state = nxt
    raise AssertionError("Fixed-point height exceeded")


def outcome(case, predicate):
    hi = extremum(case["target_clamps"], True)
    lo = extremum(case["target_clamps"], False)
    residual = evaluate(case[predicate], hi, ALL)
    healthy = evaluate(HEALTH, lo, ALL)
    return residual, healthy & ~residual, hi


def audit_trials(valid):
    mask = evaluate(BASE, extremum({}, True), ALL)
    audit = []
    for t in TRIALS:
        residual, success, _ = outcome(t, "endpoint_predicate")
        agrees = success if t["outcome"] == "positive_primary" else residual
        mask &= agrees
        audit.append(dict(name=t["name"], outcome=t["outcome"],
                          matching_assignments=agrees.bit_count(), cumulative=mask.bit_count()))
    require(mask == valid, "Full truth table disagrees with projected Z3 enumeration")
    return audit


def separating_pair(yes, no):
    """Use adjacent surviving vertices, so exactly one bit changes."""
    for i in members(yes):
        for bit in range(len(IDS)):
            j = i ^ (1 << bit)
            if (no >> j) & 1:
                return assignment(i), assignment(j)
    raise AssertionError("No single-bit separator")


# These short formulas summarize the projection. They are checked against
# the full tables below and are never constraints on the CEGAR search.
SHORT = {f"m{i}": col for i, col in enumerate(BITS.values(), 1)}
SURVIVAL = ("m11 & !(m5 | m6 | m12 | m13 | m14) & (m2 | (m1 & m9)) "
            "& (m7 | m8) & !(m3 & m15)")
RESIDUALS = ("0", "1", "m16", "m3", "m16 | m3", "m16 | (m3 & m4)")
REASONS = [
    "With CD20 off, the GC persistence route can support the rituximab endpoint together "
    "with Fc-gamma-R activation of BTK. Persistent memory B cells make this route optional.",
    "Persistent memory B cells supply BCR under CD20 depletion. GC persistence together "
    "with the Fc-gamma-R to BTK route can also sustain the required rituximab endpoint.",
    "Autonomous plasma cells can maintain IgG after GC loss. They are compatible with the "
    "positive trial constraints only if IFN signaling alone cannot sustain systemic activity.",
    "APRIL can change TACI signaling during selective BAFF loss. The dual ligand clamp "
    "removes both inputs, leaving the independent APRIL route unresolved.",
    "With FcRn off, local IgG bypass would restore immune complexes and the IFN to ISG "
    "route to systemic activity, contradicting the nipocalimab constraint.",
    "Epithelial stress is driven by a fixed input. A stress to IFN loop would preserve an "
    "ISG route to systemic activity despite the FcRn clamp in the nipocalimab condition.",
    "Under CD28 blockade the ICOS route can preserve Tfh and CD40L. A direct TCR to "
    "CD40L route can replace it in models matching the abatacept constraint.",
    "Direct TCR induction of CD40L can sustain CD40 under CD28 blockade. A Tfh bypass "
    "also suffices, so the abatacept constraint allows either or both routes.",
    "After CD20 depletion without memory persistence, the GC bypass also needs Fc-gamma-R "
    "activation of BTK. Memory persistence permits BCR to provide BTK instead.",
    "The BTK gate on myeloid activation can vary. Genetic risk supplies the alternate "
    "TLR input, and the greatest fixed point can support mutual BTK and Fc-gamma-R activation.",
    "Without BTK dependence, CD40 can sustain canonical NF-kB and GC output while BTK is "
    "clamped off. This would retain systemic activity under the remibrutinib clamp.",
    "A memory B, BTK and TLR bypass would sustain plasmablast output despite CD40 or "
    "CD40L blockade, violating the iscalimab and dazodalibep constraints.",
    "The TNF and Th1 branch can remain active after B-cell perturbation. Its sufficiency "
    "would retain systemic activity under the ianalumab clamp.",
    "IL6 and Th17 can persist despite CD40L blockade. If this branch sufficed for "
    "systemic activity, the dazodalibep constraint would fail.",
    "An IFN-only endpoint is allowed when autonomous plasma cell survival is absent. "
    "Together these mechanisms retain systemic activity after CD40L blockade.",
    "This switch feeds glandular inflammation. The ten encoded trial endpoints test systemic "
    "activity, and the baseline can sustain glandular activity through GC output alone.",
]


def deductions(valid):
    result = []
    for bit, reason in zip(NET["mechanism_bits"], REASONS, strict=True):
        key = bit["id"]
        yes, no = valid & BITS[key], valid & ~BITS[key]
        entry = dict(id=key, hypothesis=bit["description"], true_count=yes.bit_count(),
                     false_count=no.bit_count(), mechanistic_rationale=reason)
        if yes and no:
            wt, wf = separating_pair(yes, no)
            entry.update(status="UNDERDETERMINED", witness_true=wt, witness_false=wf)
        else:
            entry["status"] = "FORCED_TRUE" if yes else "RULED_OUT"
        result.append(entry)
    return result


def infer(valid):
    results, columns = [], []
    for c in CANDIDATES:
        residual, success, hi = outcome(c, "target_predicate")
        yes, no = valid & success, valid & ~success
        require(no == valid & residual, "Failure without residual activity")
        formula = next(f for f in RESIDUALS if valid & evaluate(f, SHORT, ALL) == no)
        entry = dict(c, success_count=yes.bit_count(), failure_count=no.bit_count(),
                     systemic_persistence_count=(valid & hi[E]).bit_count(),
                     glandular_persistence_count=(valid & hi[G]).bit_count(),
                     residual_activity_iff=formula)
        if yes and no:
            ws, wf = separating_pair(yes, no)
            entry.update(status="CONTINGENT", success_witness=ws, failure_witness=wf)
        else:
            entry["status"] = "UNIVERSAL_COLLAPSE" if yes else "UNIVERSALLY_INEFFECTIVE"
        results.append(entry)
        columns.append(yes)
    return results, columns


def audit_universal(valid, candidates):
    """Test necessity even if every other target in the frozen lists is disabled."""
    cases = TRIALS + CANDIDATES
    require(all(set(c["target_clamps"].values()) == {0} for c in cases), "Zero clamps")
    require(all(c["target_predicate"] == f"{E} | {G}" for c in candidates), "Joint endpoint")
    targets = set().union(*(c["target_clamps"] for c in cases))
    winner, = (c for c in candidates if c["status"] == "UNIVERSAL_COLLAPSE")
    required = set(winner["target_clamps"])

    # The parameter formula has already been checked on the entire truth table.
    # Try to refute sufficiency with a fixed point under arbitrary extra zero clamps.
    params, x = symbols("audit_", IDS), symbols("state_")
    short = {f"m{i}": p for i, p in enumerate(params.values(), 1)}
    disabled = symbols("disabled_", sorted(targets))
    search = z.Solver()
    search.add(evaluate(SURVIVAL, short, z.BoolVal(True)), z.Or(x[E], x[G]))
    search.add([disabled[k] for k in sorted(required)])
    for k, rhs in transition(x, params).items():
        search.add(x[k] == (z.And(z.Not(disabled[k]), rhs) if k in targets else rhs))
    require(not satisfiable(search), "Residual fixed point with all required clamps")

    def residual(off):
        hi = extremum(dict.fromkeys(off, 0), True)
        return valid & (hi[E] | hi[G])

    common, deletions = valid, {}
    for k in sorted(required):
        common &= residual(targets - {k})
        deletions[k] = residual(required - {k}).bit_count()
    require(common, "Missing joint witness for the maximal omissions")
    return dict(
        target_universe=sorted(targets), required_zero_clamps=sorted(required),
        universal_subsets=1 << len(targets - required),
        residual_model_counts_after_single_deletion=deletions,
        maximal_omission_witness=assignment(next(members(common))),
        proof="For zero clamps within the listed universe, both endpoints vanish in all "
              "survivors exactly when all required targets are clamped. Z3 excludes a "
              "residual fixed point with these clamps and any subset of the others. "
              "For each required target, the same witness retains activity even with "
              "all other targets in the universe disabled. Releasing further zero clamps "
              "can only increase the greatest fixed point.")


# Phase 1 panel, verified independently here at both fixed-point extrema.
# A negative number means the indicated bit is read in complemented form.
PANEL = [
    (dict(CD20_Mature_B=0, Memory_B=0, BTK=1, TypeI_IFN=1),
     {"Ectopic_GC_B": 1}),
    (dict(CD20_Mature_B=0, Immune_Complex=1, BCR=0, FcgR_Myeloid=1,
          CD40=1, Tfh_Activation=0, Ectopic_GC_B=0),
     {"Memory_B": 2, "LongLived_PlasmaCell": 3, "CD40L": 8, "BTK": 9, E: 15}),
    (dict(BAFF_Ligand=0, BTK=0, Immune_Complex=1, LongLived_PlasmaCell=0, CD28_Tcell=0),
     {"TACI_BCMA": 4, "Tfh_Activation": 7, "FcgR_Myeloid": -10, G: 16}),
]


def bit(i):
    return 1 << (i - 1)


def below(i, j):
    # Both reversed bits occur only negatively. Bit 11 is fixed on survivors.
    reverse = bit(10) | bit(11)
    return (i ^ reverse) & ~(j ^ reverse) == 0


def prove_minima(valid, profiles):
    """Prove lower bounds for arbitrary constant 0/1 clamps on any state nodes."""
    locked, value = symbols("locked_"), symbols("forced_")
    x, y = symbols("x_"), symbols("y_")

    def fp(state, index):
        rhs = transition(state, constants(assignment(index)))
        return z.And([v == z.If(locked[k], value[k], rhs[k]) for k, v in state.items()])

    def changed(state, high, i):
        low = high ^ bit(i)
        require(valid >> high & valid >> low & 1 and below(low, high), "Bad ordered pair")
        # If ordered greatest fixed points differ, the higher one cannot
        # also be a fixed point for the lower parameter vector.
        return z.And(fp(state, high), z.Not(fp(state, low)))

    def on(k):
        return z.And(locked[k], value[k])

    def off(k):
        return z.And(locked[k], z.Not(value[k]))

    p = sum(bit(i) for i in (1, 2, 7, 8, 9, 10, 11))
    q = p ^ bit(9)
    conditions = [
        (changed(x, q, 1), z.And(off("Memory_B"), z.Or(on("BTK"), on("BCR")),
                                 z.Not(off("BTK")))),
        (changed(x, p, 9), z.And(z.Not(locked["BTK"]), z.Not(on("BCR")))),
        (changed(x, p ^ bit(10), 10), off("BTK")),
    ]
    for premise, necessary in conditions:
        require(satisfiable(z.Solver(), premise), "Vacuous clamp implication")
        require(not satisfiable(z.Solver(), premise, z.Not(necessary)), "Clamp implication")
    for (_, a), (_, b) in combinations(conditions, 2):
        require(not satisfiable(z.Solver(), a, b), "Compatible contexts")

    # Under the first condition any fixed point remains fixed on changing
    # bits 2 and 9 arbitrarily. Thus even the greatest points are identical.
    params = symbols("free_", IDS)
    altered = params | {IDS[1]: z.Bool("alt2"), IDS[8]: z.Bool("alt9")}
    f, g = transition(x, params), transition(x, altered)
    fixed = z.And([v == z.If(locked[k], value[k], f[k]) for k, v in x.items()])
    change = z.Or([z.And(z.Not(locked[k]), f[k] != g[k]) for k in x])
    require(not satisfiable(z.Solver(), conditions[0][1], fixed, change), "Independence")

    # Nine outputs imply four ones at p and five zeros. The lower set
    # uses 15 of 16 four-bit codes. Each active column has weight 7 or 8.
    lower = [i for i in members(valid) if below(i, p)]
    upper = [i for i in members(valid) if below(p, i)]
    require((len(lower), len(upper)) == (15, 24), "Order intervals")
    col = {i: z.Bool(f"read_{i}") for i in lower}
    check = z.Solver()
    check.add(col[q], z.Not(col[q ^ bit(1)]))
    for i in lower:
        for j in lower:
            if below(i, j):
                check.add(z.Implies(col[i], col[j]))
            if (i ^ j) & ~(bit(2) | bit(9)) == 0:
                check.add(col[i] == col[j])
    weight = z.Sum([z.If(v, 1, 0) for v in col.values()])
    require(not satisfiable(check, weight >= 7, weight <= 8), "Nine-readout bound")

    # Even if only responses matter, one shared context cannot separate
    # three ordered survivors p < p+m3 < p+m3+m4 at their greatest points.
    b = p | bit(3)
    c = b | bit(4)
    require(len({profiles[i] for i in (p, b, c)}) == 3, "Profiles must differ")
    ordered = z.And([z.Implies(x[k], y[k]) for k in x])
    require(not satisfiable(z.Solver(), changed(x, b, 3), changed(y, c, 4), ordered),
            "One-context response bound")


def experiments(valid, successes):
    panel, readings, selector = [], [], []
    for n, (clamps, readouts) in enumerate(PANEL, 1):
        lo, hi = extremum(clamps, False), extremum(clamps, True)
        decode = {}
        for node, i in readouts.items():
            key = IDS[abs(i) - 1]
            target = BITS[key] ^ (ALL if i < 0 else 0)
            require(valid & ((lo[node] ^ target) | (hi[node] ^ target)) == 0, node)
            decode[node] = ("!" if i < 0 else "") + key
            readings.append(hi[node])
            if i in (3, 4, 16):
                selector.append((n, node, hi[node]))
        panel.append(dict(context=n, target_clamps=clamps, readouts=decode))

    def code(columns, model):
        return "".join(str((column >> model) & 1) for column in columns)

    models = list(members(valid))
    require(len({code(readings, j) for j in models}) == len(models), "Panel collision")
    profiles = {j: code(successes, j) for j in models}
    by_code, counts = {}, {}
    for j, profile in profiles.items():
        key = code([mask for _, _, mask in selector], j)
        require(by_code.setdefault(key, profile) == profile, "Response collision")
        counts[profile] = counts.get(profile, 0) + 1
    require(len(counts) == 5 and len(selector) == 3, "Response signatures")
    prove_minima(valid, profiles)
    audit = dict(
        design="Fixed panel of binary node readings under arbitrary constant state clamps. "
               "Inputs stay fixed. Each reading must work at every fixed point. The lower "
               "bounds count distinct contexts and readings, not individual clamped nodes.",
        decoding="Each node equals the indicated bit or its negation at both extremal fixed "
                 "points for every surviving model. Monotonicity bounds every other fixed "
                 "point between them. Combine the decoded bits with the six fixed deductions.",
        distinct_mechanisms=len(models), minimum_contexts=len(panel), minimum_readouts=len(readings),
        context_proof="Use one-based bit indices. Reverse m10 in the order on survivors. "
                      "All rules increase in this order, so greatest fixed points are ordered. "
                      "Let p have exactly bits 1,2,7,8,9,10,11 on. A higher greatest point "
                      "must violate a lower equation to distinguish an ordered pair. "
                      "Flipping m1 at p with m9 cleared requires Memory_B fixed off, BTK or "
                      "BCR fixed on and BTK not fixed off. Flipping m9 at p requires free BTK "
                      "and BCR not fixed on. Flipping m10 at p requires BTK fixed off. "
                      "Z3 proves these three necessary conditions pairwise incompatible.",
        readout_proof="At p the lower and upper sets have 15 and 24 members including p. "
                      "At greatest points each output is monotone, so nine outputs would need "
                      "four ones and five zeros at p. The lower set would fill 15 of 16 codes "
                      "on the four active coordinates, each with seven or eight ones. "
                      "A column separating the m1 pair above is independent of m2 and m9 "
                      "because of the forced clamps. On the lower set it vanishes when m1=0 "
                      "by monotonicity and independence. When m1=1 the three allowed (m2,m9) "
                      "choices contribute in triples. Z3 excludes both required weights.",
        response_only=dict(
            minimum_contexts=2, minimum_readouts=3,
            ordered_tests=[dict(context=n, node=k) for n, k, _ in selector],
            encoding="Read the three tests in order. Each response string uses candidate "
                     "order in the frozen JSON, with 1 for collapse and 0 for failure.",
            readouts_to_response=dict(sorted(by_code.items())), models_per_response=counts,
            proof="Five response profiles exceed the four codes of two binary tests. "
                  "Consider p, p with m3 on, then both m3 and m4 on. Their profiles differ. "
                  "At ordered greatest points, separating the first two requires TACI_BCMA "
                  "on in the middle. Separating the last two requires TACI_BCMA unclamped "
                  "and BAFF_Ligand off at the top. Then BAFF is off in the middle too, "
                  "where m4 is zero, contradicting TACI_BCMA on. Z3 excludes a single context."
        ))
    return panel, audit


def main():
    check_polarities()
    valid, cuts = synthesize()
    trials = audit_trials(valid)
    require(evaluate(SURVIVAL, SHORT, ALL) == valid, "Projection formula mismatch")
    hypotheses = deductions(valid)
    candidates, successes = infer(valid)
    panel, proof = experiments(valid, successes)
    certificate = dict(
        status="solved", global_consistency="SAT", consistent_model_count=valid.bit_count(),
        witness_mechanism=assignment(next(members(valid))),
        synthesis_audit=dict(
            network_sha256=SPEC["network_skeleton_sha256"], parameter_space=SIZE,
            cegar_refinements=cuts, projected_enumeration="UNSAT after blocking all survivors",
            cross_check="Exact equality with the full fixed-point truth table. Baseline "
                        "requires a joint active fixed point. Each failed trial requires "
                        "an active systemic fixed point. Each positive trial and successful "
                        "candidate excludes all target-positive fixed points and admits a "
                        "healthy fixed point with the same inputs and clamps.",
            bit_numbering="m1 through m16 follow hypothesis_deductions in skeleton order.",
            consistency_iff=SURVIVAL, trials=trials),
        hypothesis_deductions=hypotheses, combination_inference=candidates,
        universal_collapse_audit=audit_universal(valid, candidates),
        discriminating_experiments=panel, experiment_audit=proof,
        biological_scope_and_limitations=(
            "These Z3 deductions concern only the frozen Boolean rules, fixed inputs, "
            "ideal clamps and supplied trial labels. Model counts are not patient frequencies. "
            "Eliminating two Boolean endpoints does not establish clinical benefit or safety. "
            "The proposed readouts require wet-lab validation, and any treatment inference "
            "requires independent clinical testing."))
    (HERE / "certificate.json").write_text(json.dumps(certificate, indent=2) + "\n")
    print(f"SAT: {valid.bit_count()}/{SIZE} assignments, {cuts} CEGAR refinements, "
          f"{len(trials)} trials, {len(hypotheses)} hypotheses, {len(candidates)} candidates")
    print(f"Minimum panel: {proof['minimum_readouts']} readings, {len(panel)} contexts")


if __name__ == "__main__":
    main()
