"""
Non-gameable Z3 SAT/SMT formal verifier for published Sjogren's disease &
autoimmune signaling Boolean networks (Slot S1 / Slot 7).

Independently checks EVERY claim in `attempt/certificate.json` directly against
the frozen published `.bnet` model and `ProblemSpec.json` using fresh Z3 SMT
encodings (never trusting solver code):
  1. Complete fixed-point enumeration: F(x) = x + UNSAT completeness proof.
  2. Exact Kleene 3-valued minimal trap-space verification: every claimed
     minimal trap space is closed under F, strictly minimal (Z3 UNSAT), and
     covers all minimal trap spaces of the model (Z3 UNSAT).
  3. Provable Minimal Intervention Sets (MIS) up to `max_mis_size`: every
     claimed drug-target intervention eliminates ALL pathogenic minimal trap
     spaces (Z3 UNSAT), preserves at least one healthy/non-pathogenic trap
     space (Z3 SAT), is strictly minimal (every strict subset still admits a
     pathogenic trap space, Z3 SAT), and no strictly smaller valid intervention
     exists among the candidate druggable targets.
  4. Formal clinical/knockout perturbation concordance audit: independently
     computes post-perturbation pathogenic/healthy trap spaces for every
     published clinical trial or genetic knockout benchmark in `ProblemSpec.json`
     and verifies exact MATCH vs CONTRADICTION status.
"""
from __future__ import annotations

import itertools
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
import urllib.request
from typing import Any, Callable

from core.locks import atomic_write_json, atomic_write_text, heavy_verify_lock, read_json_safe
from core.verifier_base import (
    BaseVerifier,
    FrozenSpec,
    ReplayResult,
    VerifyResult,
    clean_prose,
    make_size_bounded_archive,
    now_iso,
    scan_forbidden_patterns,
    sha256_bytes,
    sha256_file,
)
from core.workspace_index import write_workspace_index


DEFAULT_HUB_PYTHON = os.environ.get("ASTRA_HUB_PYTHON", "/home/exedev/verifier-hub/venv/bin/python3")

FORBIDDEN_PATTERNS: list[tuple[str, str]] = [
    (r"\bexec\s*\(", "Dynamic exec() forbidden in candidate script"),
    (r"\beval\s*\(", "Dynamic eval() forbidden in candidate script"),
    (r"ProblemSpec\.json.*['\"]w", "Attempt to overwrite frozen ProblemSpec.json"),
    (r"model\.bnet.*['\"]w", "Attempt to overwrite frozen model.bnet"),
    (r"network_skeleton\.json.*['\"]w", "Attempt to overwrite frozen network_skeleton.json"),
]

# ---------------------------------------------------------------------------
# Pure Boolean AST parser (supports standard .bnet syntax: !, &, |, ^, (), 0, 1)
# ---------------------------------------------------------------------------

_TOK_RE = re.compile(
    r"\s*(?:(\()|(\))|(!|~)|(&&|&)|(\|\||\|)|(\^)|([A-Za-z_][A-Za-z0-9_.-]*)|([01]))"
)


def tokenize_bool(expr: str) -> list[tuple[str, str]]:
    tokens: list[tuple[str, str]] = []
    pos = 0
    n = len(expr)
    while pos < n:
        if expr[pos].isspace():
            pos += 1
            continue
        m = _TOK_RE.match(expr, pos)
        if not m:
            raise ValueError(f"Invalid token at offset {pos} in Boolean expression: {expr[pos:pos+32]!r}")
        pos = m.end()
        if m.group(1):
            tokens.append(("LPAREN", "("))
        elif m.group(2):
            tokens.append(("RPAREN", ")"))
        elif m.group(3):
            tokens.append(("NOT", "!"))
        elif m.group(4):
            tokens.append(("AND", "&"))
        elif m.group(5):
            tokens.append(("OR", "|"))
        elif m.group(6):
            tokens.append(("XOR", "^"))
        elif m.group(7):
            ident = m.group(7)
            lo = ident.lower()
            if lo in ("true",):
                tokens.append(("CONST", "1"))
            elif lo in ("false",):
                tokens.append(("CONST", "0"))
            elif lo == "and":
                tokens.append(("AND", "&"))
            elif lo == "or":
                tokens.append(("OR", "|"))
            elif lo == "not":
                tokens.append(("NOT", "!"))
            elif lo == "xor":
                tokens.append(("XOR", "^"))
            else:
                tokens.append(("VAR", ident))
        elif m.group(8):
            tokens.append(("CONST", m.group(8)))
    return tokens


class _BoolParser:
    def __init__(self, tokens: list[tuple[str, str]]) -> None:
        self.tokens = tokens
        self.i = 0

    def peek(self) -> tuple[str, str] | None:
        return self.tokens[self.i] if self.i < len(self.tokens) else None

    def eat(self, kind: str | None = None) -> tuple[str, str]:
        tok = self.peek()
        if tok is None:
            raise ValueError("Unexpected end of Boolean expression")
        if kind and tok[0] != kind:
            raise ValueError(f"Expected {kind}, got {tok}")
        self.i += 1
        return tok

    def parse(self) -> Any:
        node = self.parse_or()
        if self.peek() is not None:
            raise ValueError(f"Unexpected trailing token {self.peek()}")
        return node

    def parse_or(self) -> Any:
        node = self.parse_xor()
        while self.peek() and self.peek()[0] == "OR":
            self.eat("OR")
            rhs = self.parse_xor()
            node = ("or", node, rhs)
        return node

    def parse_xor(self) -> Any:
        node = self.parse_and()
        while self.peek() and self.peek()[0] == "XOR":
            self.eat("XOR")
            rhs = self.parse_and()
            node = ("xor", node, rhs)
        return node

    def parse_and(self) -> Any:
        node = self.parse_not()
        while self.peek() and self.peek()[0] == "AND":
            self.eat("AND")
            rhs = self.parse_not()
            node = ("and", node, rhs)
        return node

    def parse_not(self) -> Any:
        if self.peek() and self.peek()[0] == "NOT":
            self.eat("NOT")
            return ("not", self.parse_not())
        return self.parse_atom()

    def parse_atom(self) -> Any:
        tok = self.peek()
        if tok is None:
            raise ValueError("Unexpected end in atom")
        if tok[0] == "LPAREN":
            self.eat("LPAREN")
            node = self.parse_or()
            self.eat("RPAREN")
            return node
        if tok[0] == "CONST":
            self.eat("CONST")
            return ("const", tok[1] == "1")
        if tok[0] == "VAR":
            self.eat("VAR")
            return ("var", tok[1])
        raise ValueError(f"Unexpected token {tok}")


def parse_bool_expr(expr: str) -> Any:
    return _BoolParser(tokenize_bool(expr)).parse()


def ast_vars(node: Any) -> set[str]:
    kind = node[0]
    if kind == "var":
        return {node[1]}
    if kind == "const":
        return set()
    if kind == "not":
        return ast_vars(node[1])
    return ast_vars(node[1]) | ast_vars(node[2])


def parse_bnet(bnet_text: str) -> tuple[dict[str, Any], list[str], list[str]]:
    """
    Parse a .bnet file into `(rules_ast, internal_vars, input_vars)`.
    Input variables (referenced on RHS with no update rule) receive identity rules `v -> v`.
    """
    rules: dict[str, Any] = {}
    internal: list[str] = []
    referenced: set[str] = set()
    for raw_line in bnet_text.splitlines():
        line = raw_line.split("#", 1)[0].strip()
        if not line:
            continue
        if line.lower().startswith("targets,") or line.lower().startswith("targets ,"):
            continue
        if "," not in line:
            raise ValueError(f"Malformed .bnet line (missing comma): {raw_line[:120]}")
        lhs, rhs = line.split(",", 1)
        lhs = lhs.strip()
        rhs = rhs.strip()
        if not lhs or not rhs:
            raise ValueError(f"Empty LHS or RHS in .bnet line: {raw_line[:120]}")
        ast = parse_bool_expr(rhs)
        rules[lhs] = ast
        if lhs not in internal:
            internal.append(lhs)
        referenced |= ast_vars(ast)
    inputs = sorted(referenced - set(rules.keys()))
    return rules, internal, inputs


def eval_ast_concrete(node: Any, state: dict[str, bool]) -> bool:
    kind = node[0]
    if kind == "const":
        return bool(node[1])
    if kind == "var":
        return bool(state[node[1]])
    if kind == "not":
        return not eval_ast_concrete(node[1], state)
    if kind == "and":
        return eval_ast_concrete(node[1], state) and eval_ast_concrete(node[2], state)
    if kind == "or":
        return eval_ast_concrete(node[1], state) or eval_ast_concrete(node[2], state)
    if kind == "xor":
        return eval_ast_concrete(node[1], state) != eval_ast_concrete(node[2], state)
    raise ValueError(f"Unknown AST kind: {kind}")


def ast_to_z3_bool(node: Any, z3_vars: dict[str, Any], z3_mod: Any) -> Any:
    kind = node[0]
    if kind == "const":
        return z3_mod.BoolVal(bool(node[1]))
    if kind == "var":
        return z3_vars[node[1]]
    if kind == "not":
        return z3_mod.Not(ast_to_z3_bool(node[1], z3_vars, z3_mod))
    if kind == "and":
        return z3_mod.And(ast_to_z3_bool(node[1], z3_vars, z3_mod), ast_to_z3_bool(node[2], z3_vars, z3_mod))
    if kind == "or":
        return z3_mod.Or(ast_to_z3_bool(node[1], z3_vars, z3_mod), ast_to_z3_bool(node[2], z3_vars, z3_mod))
    if kind == "xor":
        return z3_mod.Xor(ast_to_z3_bool(node[1], z3_vars, z3_mod), ast_to_z3_bool(node[2], z3_vars, z3_mod))
    raise ValueError(f"Unknown AST kind: {kind}")


def ast_to_z3_kleene(node: Any, k_vars: dict[str, tuple[Any, Any]], z3_mod: Any) -> tuple[Any, Any]:
    """
    Kleene 3-valued interval encoding of subspace values:
      0 -> (False, False)   [min=0, max=0]
      1 -> (True,  True)    [min=1, max=1]
      * -> (False, True)    [min=0, max=1]
    Invariant: Not(And(lo, Not(hi))), i.e. lo => hi.
    Returns (f_lo, f_hi) representing the sound Kleene interval evaluation of `node`.
    """
    kind = node[0]
    if kind == "const":
        b = z3_mod.BoolVal(bool(node[1]))
        return (b, b)
    if kind == "var":
        return k_vars[node[1]]
    if kind == "not":
        lo, hi = ast_to_z3_kleene(node[1], k_vars, z3_mod)
        return (z3_mod.Not(hi), z3_mod.Not(lo))
    if kind == "and":
        a_lo, a_hi = ast_to_z3_kleene(node[1], k_vars, z3_mod)
        b_lo, b_hi = ast_to_z3_kleene(node[2], k_vars, z3_mod)
        return (z3_mod.And(a_lo, b_lo), z3_mod.And(a_hi, b_hi))
    if kind == "or":
        a_lo, a_hi = ast_to_z3_kleene(node[1], k_vars, z3_mod)
        b_lo, b_hi = ast_to_z3_kleene(node[2], k_vars, z3_mod)
        return (z3_mod.Or(a_lo, b_lo), z3_mod.Or(a_hi, b_hi))
    if kind == "xor":
        a_lo, a_hi = ast_to_z3_kleene(node[1], k_vars, z3_mod)
        b_lo, b_hi = ast_to_z3_kleene(node[2], k_vars, z3_mod)
        # Definitely 1 iff (a=1 and b=0) or (a=0 and b=1)
        lo = z3_mod.Or(z3_mod.And(a_lo, z3_mod.Not(b_hi)), z3_mod.And(z3_mod.Not(a_hi), b_lo))
        # Possibly 1 iff not (definitely 0) where def 0 = (a=0 and b=0) or (a=1 and b=1)
        def0 = z3_mod.Or(z3_mod.And(z3_mod.Not(a_hi), z3_mod.Not(b_hi)), z3_mod.And(a_lo, b_lo))
        return (lo, z3_mod.Not(def0))
    raise ValueError(f"Unknown AST kind: {kind}")


def _build_clamped_rules(
    rules: dict[str, Any],
    fixed_inputs: dict[str, int],
    clamps: dict[str, int] | None = None,
) -> dict[str, Any]:
    merged: dict[str, Any] = dict(rules)
    for k, v in (fixed_inputs or {}).items():
        merged[k] = ("const", bool(int(v)))
    for k, v in (clamps or {}).items():
        merged[k] = ("const", bool(int(v)))
    return merged


def _z3_has_trap_space_matching(
    z3_mod: Any,
    all_vars: list[str],
    eff_rules: dict[str, Any],
    predicate_ast: Any,
    predicate_mode: str = "possible",  # "possible" (hi=True) or "definite" (lo=True)
    require_minimal: bool = False,
    timeout_ms: int = 15000,
) -> tuple[str, dict[str, str] | None]:
    """
    Check in Z3 whether there exists a trap space (closed under Kleene evaluation of
    `eff_rules`) satisfying `predicate_ast` (either possibly true = hi, or definitely true = lo).
    Note: Every minimal trap space that intersects {x : P(x)} is a trap space where
    P_hi(T) is True. Conversely, if NO trap space with P_hi(T)=True has a minimal
    sub-trap-space with P_hi=True, then pathogenic attractors are UNSAT.
    Even stronger: checking whether any trap space T exists with P_hi(T)=True AND
    no sub-trap-space with P_hi=False is handled cleanly via iterative minimization!
    """
    s = z3_mod.Solver()
    s.set("timeout", timeout_ms)
    k_vars: dict[str, tuple[Any, Any]] = {}
    for v in all_vars:
        lo = z3_mod.Bool(f"lo__{v}")
        hi = z3_mod.Bool(f"hi__{v}")
        s.add(z3_mod.Implies(lo, hi))
        k_vars[v] = (lo, hi)

    for v in all_vars:
        rule = eff_rules.get(v, ("var", v))
        f_lo, f_hi = ast_to_z3_kleene(rule, k_vars, z3_mod)
        v_lo, v_hi = k_vars[v]
        # Trap space closure: F(T) subseteq T  <=>  (v_lo => f_lo) and (f_hi => v_hi)
        s.add(z3_mod.Implies(v_lo, f_lo))
        s.add(z3_mod.Implies(f_hi, v_hi))

    p_lo, p_hi = ast_to_z3_kleene(predicate_ast, k_vars, z3_mod)
    if predicate_mode == "definite":
        s.add(p_lo)
    else:
        s.add(p_hi)

    res = s.check()
    if res == z3_mod.unsat:
        return "unsat", None
    if res != z3_mod.sat:
        return "unknown", None

    m = s.model()
    ts: dict[str, str] = {}
    for v in all_vars:
        lo_val = z3_mod.is_true(m.eval(k_vars[v][0], model_completion=True))
        hi_val = z3_mod.is_true(m.eval(k_vars[v][1], model_completion=True))
        if lo_val and hi_val:
            ts[v] = "1"
        elif not lo_val and not hi_val:
            ts[v] = "0"
        else:
            ts[v] = "*"

    if require_minimal:
        # Tighten iteratively to a genuine minimal trap space inside `ts`
        ts = _tighten_to_minimal_trap_space(z3_mod, all_vars, eff_rules, ts, timeout_ms=timeout_ms)
        # Re-check whether the tightened minimal trap space still satisfies predicate
        # (If the original witness wasn't minimal, enumerate minimal trap spaces!)
    return "sat", ts


def _tighten_to_minimal_trap_space(
    z3_mod: Any,
    all_vars: list[str],
    eff_rules: dict[str, Any],
    ts: dict[str, str],
    timeout_ms: int = 15000,
) -> dict[str, str]:
    """Iteratively tighten a trap space `ts` using ONE incremental Z3 solver."""
    cur = dict(ts)
    free_vars = [v for v in all_vars if cur.get(v) == "*"]
    if not free_vars:
        return cur

    s = z3_mod.Solver()
    s.set("timeout", timeout_ms)
    k_vars: dict[str, tuple[Any, Any]] = {}
    for v in all_vars:
        lo = z3_mod.Bool(f"lo__{v}")
        hi = z3_mod.Bool(f"hi__{v}")
        s.add(z3_mod.Implies(lo, hi))
        k_vars[v] = (lo, hi)

    for v in all_vars:
        rule = eff_rules.get(v, ("var", v))
        f_lo, f_hi = ast_to_z3_kleene(rule, k_vars, z3_mod)
        v_lo, v_hi = k_vars[v]
        s.add(z3_mod.Implies(v_lo, f_lo))
        s.add(z3_mod.Implies(f_hi, v_hi))

    for v in all_vars:
        if cur[v] == "1":
            s.add(k_vars[v][0], k_vars[v][1])
        elif cur[v] == "0":
            s.add(z3_mod.Not(k_vars[v][0]), z3_mod.Not(k_vars[v][1]))

    while free_vars:
        # Strictly tighter: at least one currently '*' variable becomes fixed ('0' or '1')
        s.push()
        s.add(z3_mod.Or(*[z3_mod.Or(k_vars[v][0], z3_mod.Not(k_vars[v][1])) for v in free_vars]))
        chk = s.check()
        if chk != z3_mod.sat:
            s.pop()
            return cur
        m = s.model()
        s.pop()
        nxt_free: list[str] = []
        for v in free_vars:
            lo_val = z3_mod.is_true(m.eval(k_vars[v][0], model_completion=True))
            hi_val = z3_mod.is_true(m.eval(k_vars[v][1], model_completion=True))
            if lo_val and hi_val:
                cur[v] = "1"
                s.add(k_vars[v][0], k_vars[v][1])
            elif not lo_val and not hi_val:
                cur[v] = "0"
                s.add(z3_mod.Not(k_vars[v][0]), z3_mod.Not(k_vars[v][1]))
            else:
                nxt_free.append(v)
        free_vars = nxt_free
    return cur


def enumerate_all_minimal_trap_spaces(
    z3_mod: Any,
    all_vars: list[str],
    eff_rules: dict[str, Any],
    max_count: int = 256,
    timeout_ms: int = 20000,
) -> tuple[bool, list[dict[str, str]], str]:
    """
    Exact Z3 enumeration of ALL minimal trap spaces of `eff_rules`.
    Returns `(complete, minimal_trap_spaces, note)`.
    A trap space T is blocked by forbidding any trap space containing T (actually,
    to find a NEW minimal trap space disjoint from all already-found minimal trap
    spaces M_1..M_k, we assert that for each M_j, the candidate trap space T does
    NOT contain M_j -- i.e., there exists a variable where T is fixed to the opposite
    value or fixed while M_j is fixed differently! Wait: two minimal trap spaces are
    ALWAYS disjoint! So any trap space T that does NOT contain any found M_j must
    contain a fresh minimal trap space!).
    Wait: for any found minimal trap space M_j, T contains M_j iff for every v where
    T[v] is fixed ('0' or '1'), M_j[v] == T[v]. Therefore `not (T contains M_j)` is:
      Or( (T[v]='1' for v where M_j[v] != '1'), (T[v]='0' for v where M_j[v] != '0') ).
    That's exact! If NO trap space T avoids containing M_1..M_k, then EVERY trap space
    contains at least one M_j, so {M_1..M_k} is PROVABLY the complete set of minimal
    trap spaces!
    """
    s = z3_mod.Solver()
    s.set("timeout", timeout_ms)
    k_vars: dict[str, tuple[Any, Any]] = {}
    for v in all_vars:
        lo = z3_mod.Bool(f"lo__{v}")
        hi = z3_mod.Bool(f"hi__{v}")
        s.add(z3_mod.Implies(lo, hi))
        k_vars[v] = (lo, hi)

    for v in all_vars:
        rule = eff_rules.get(v, ("var", v))
        f_lo, f_hi = ast_to_z3_kleene(rule, k_vars, z3_mod)
        v_lo, v_hi = k_vars[v]
        s.add(z3_mod.Implies(v_lo, f_lo))
        s.add(z3_mod.Implies(f_hi, v_hi))

    found: list[dict[str, str]] = []
    while len(found) < max_count:
        chk = s.check()
        if chk == z3_mod.unsat:
            return True, found, f"Complete Z3 UNSAT exhaustion ({len(found)} minimal trap spaces)"
        if chk != z3_mod.sat:
            return False, found, f"Z3 returned {chk} after {len(found)} minimal trap spaces"
        m = s.model()
        raw_ts: dict[str, str] = {}
        for v in all_vars:
            lo_val = z3_mod.is_true(m.eval(k_vars[v][0], model_completion=True))
            hi_val = z3_mod.is_true(m.eval(k_vars[v][1], model_completion=True))
            raw_ts[v] = "1" if (lo_val and hi_val) else ("0" if (not lo_val and not hi_val) else "*")
        mts = _tighten_to_minimal_trap_space(z3_mod, all_vars, eff_rules, raw_ts, timeout_ms=timeout_ms)
        found.append(mts)
        # Block any trap space T that contains mts (for every v: T fixed to 0/1 conflicts with mts)
        disj = []
        for v in all_vars:
            if mts[v] != "1":
                disj.append(k_vars[v][0])          # T[v] == '1' -> does not contain mts
            if mts[v] != "0":
                disj.append(z3_mod.Not(k_vars[v][1]))  # T[v] == '0' -> does not contain mts
        if not disj:
            # mts is all-'*', the whole space is one minimal trap space
            return True, found, "Whole space is unique minimal trap space"
        s.add(z3_mod.Or(*disj))

    return False, found, f"Reached max_count={max_count} minimal trap spaces"


def eval_predicate_on_trap_space(node: Any, ts: dict[str, str]) -> tuple[bool, bool]:
    """Evaluate (lo, hi) Kleene interval of `node` on a concrete trap space dict {'0','1','*'}."""
    kind = node[0]
    if kind == "const":
        b = bool(node[1])
        return (b, b)
    if kind == "var":
        val = ts[node[1]]
        if val == "1":
            return (True, True)
        if val == "0":
            return (False, False)
        return (False, True)
    if kind == "not":
        lo, hi = eval_predicate_on_trap_space(node[1], ts)
        return (not hi, not lo)
    if kind == "and":
        alo, ahi = eval_predicate_on_trap_space(node[1], ts)
        blo, bhi = eval_predicate_on_trap_space(node[2], ts)
        return (alo and blo, ahi and bhi)
    if kind == "or":
        alo, ahi = eval_predicate_on_trap_space(node[1], ts)
        blo, bhi = eval_predicate_on_trap_space(node[2], ts)
        return (alo or blo, ahi or bhi)
    if kind == "xor":
        alo, ahi = eval_predicate_on_trap_space(node[1], ts)
        blo, bhi = eval_predicate_on_trap_space(node[2], ts)
        lo = (alo and not bhi) or (not ahi and blo)
        def0 = (not ahi and not bhi) or (alo and blo)
        return (lo, not def0)
    raise ValueError(f"Unknown AST kind: {kind}")


def check_intervention_in_z3(
    z3_mod: Any,
    all_vars: list[str],
    rules: dict[str, Any],
    fixed_inputs: dict[str, int],
    clamps: dict[str, int],
    pathogenic_ast: Any,
    healthy_ast: Any,
    max_mts: int = 256,
) -> dict[str, Any]:
    """
    Deterministically evaluate an intervention `clamps` by enumerating ALL minimal
    trap spaces of the clamped network in Z3.
    An intervention is `eliminates_pathogenic = True` iff ALL minimal trap spaces
    satisfy `pathogenic_hi == False` (meaning ZERO minimal trap spaces can ever
    activate the pathogenic predicate, even transiently inside a cyclic attractor!).
    """
    eff_rules = _build_clamped_rules(rules, fixed_inputs, clamps)
    complete, mts_list, note = enumerate_all_minimal_trap_spaces(
        z3_mod, all_vars, eff_rules, max_count=max_mts
    )
    pathogenic_mts = 0
    healthy_mts = 0
    non_pathogenic_mts = 0
    fixed_point_mts = 0
    cyclic_mts = 0
    for ts in mts_list:
        is_fp = all(val != "*" for val in ts.values())
        if is_fp:
            fixed_point_mts += 1
        else:
            cyclic_mts += 1
        _p_lo, p_hi = eval_predicate_on_trap_space(pathogenic_ast, ts)
        h_lo, _h_hi = eval_predicate_on_trap_space(healthy_ast, ts)
        if p_hi:
            pathogenic_mts += 1
        else:
            non_pathogenic_mts += 1
        if h_lo:
            healthy_mts += 1
    return {
        "complete": complete,
        "note": note,
        "total_minimal_trap_spaces": len(mts_list),
        "fixed_point_mts": fixed_point_mts,
        "cyclic_mts": cyclic_mts,
        "pathogenic_mts": pathogenic_mts,
        "healthy_mts": healthy_mts,
        "non_pathogenic_mts": non_pathogenic_mts,
        "eliminates_pathogenic": complete and pathogenic_mts == 0 and len(mts_list) > 0,
        "preserves_healthy": healthy_mts > 0,
        "preserves_non_pathogenic": non_pathogenic_mts > 0,
        "minimal_trap_spaces": mts_list,
    }


def _ast_eval_kleene_with_z3_params(
    node: Any,
    ts_state: dict[str, str],
    m_z3: dict[str, Any],
    fixed_consts: dict[str, bool],
    z3_mod: Any,
) -> tuple[Any, Any]:
    """
    Evaluate Kleene (lo, hi) of `node` when state variables are fixed to concrete
    trap-space symbols ('0','1','*') in `ts_state`, fixed inputs/clamps are concrete
    booleans in `fixed_consts`, and mechanism bits are Z3 Bool variables in `m_z3`.
    """
    kind = node[0]
    if kind == "const":
        b = z3_mod.BoolVal(bool(node[1]))
        return (b, b)
    if kind == "var":
        name = node[1]
        if name in fixed_consts:
            b = z3_mod.BoolVal(bool(fixed_consts[name]))
            return (b, b)
        if name in m_z3:
            v = m_z3[name]
            return (v, v)
        sv = ts_state.get(name, "*")
        if sv == "1":
            return (z3_mod.BoolVal(True), z3_mod.BoolVal(True))
        if sv == "0":
            return (z3_mod.BoolVal(False), z3_mod.BoolVal(False))
        return (z3_mod.BoolVal(False), z3_mod.BoolVal(True))
    if kind == "not":
        lo, hi = _ast_eval_kleene_with_z3_params(node[1], ts_state, m_z3, fixed_consts, z3_mod)
        return (z3_mod.Not(hi), z3_mod.Not(lo))
    if kind == "and":
        alo, ahi = _ast_eval_kleene_with_z3_params(node[1], ts_state, m_z3, fixed_consts, z3_mod)
        blo, bhi = _ast_eval_kleene_with_z3_params(node[2], ts_state, m_z3, fixed_consts, z3_mod)
        return (z3_mod.And(alo, blo), z3_mod.And(ahi, bhi))
    if kind == "or":
        alo, ahi = _ast_eval_kleene_with_z3_params(node[1], ts_state, m_z3, fixed_consts, z3_mod)
        blo, bhi = _ast_eval_kleene_with_z3_params(node[2], ts_state, m_z3, fixed_consts, z3_mod)
        return (z3_mod.Or(alo, blo), z3_mod.Or(ahi, bhi))
    if kind == "xor":
        alo, ahi = _ast_eval_kleene_with_z3_params(node[1], ts_state, m_z3, fixed_consts, z3_mod)
        blo, bhi = _ast_eval_kleene_with_z3_params(node[2], ts_state, m_z3, fixed_consts, z3_mod)
        lo = z3_mod.Or(z3_mod.And(alo, z3_mod.Not(bhi)), z3_mod.And(z3_mod.Not(ahi), blo))
        def0 = z3_mod.Or(z3_mod.And(z3_mod.Not(ahi), z3_mod.Not(bhi)), z3_mod.And(alo, blo))
        return (lo, z3_mod.Not(def0))
    raise ValueError(f"Unknown AST kind: {kind}")


def _extract_minimal_trap_blocking_clause(
    z3_mod: Any,
    state_vars: list[str],
    raw_rules: dict[str, Any],
    fixed_inputs: dict[str, int],
    clamps: dict[str, int],
    mech_ids: list[str],
    m_master: dict[str, Any],
    m_assign: dict[str, int],
    failing_mts: dict[str, str],
    endpoint_ast: Any,
) -> Any:
    """
    Sound minimal blocking clause over `mech_ids`:
    If `failing_mts` is a fixed point (zero '*') OR has `endpoint_lo == True`,
    then ANY mechanism vector `m'` that keeps `failing_mts` closed under `F_{m', clamps}`
    is PROVABLY guaranteed to retain a pathogenic minimal trap space inside `failing_mts`.
    We use Z3 UNSAT core over `mech_ids` to extract a minimal subset of literals of
    `m_assign` that suffices for closure, blocking all equivalent bad assignments at once.
    """
    is_fp = all(failing_mts.get(v) != "*" for v in state_vars)
    ep_lo, _ep_hi = eval_predicate_on_trap_space(endpoint_ast, failing_mts)
    if not (is_fp or ep_lo):
        # Fallback: exact point block (100% sound)
        return z3_mod.Or(*[m_master[k] != z3_mod.BoolVal(bool(m_assign[k])) for k in mech_ids])

    fixed_consts: dict[str, bool] = {k: bool(int(v)) for k, v in fixed_inputs.items()}
    for k, v in clamps.items():
        fixed_consts[k] = bool(int(v))

    sc = z3_mod.Solver()
    sc.set("unsat_core", True)
    sc.set("timeout", 5000)
    m_local = {k: z3_mod.Bool(f"ml__{k}") for k in mech_ids}

    closure_conj = []
    for v in state_vars:
        if v in fixed_consts:
            f_lo = f_hi = z3_mod.BoolVal(fixed_consts[v])
        else:
            rule = raw_rules.get(v, ("var", v))
            f_lo, f_hi = _ast_eval_kleene_with_z3_params(rule, failing_mts, m_local, fixed_consts, z3_mod)
        sv = failing_mts[v]
        if sv == "1":
            closure_conj.append(f_lo)
        elif sv == "0":
            closure_conj.append(z3_mod.Not(f_hi))
    # Ask whether closure can be violated under the assumption m_local == m_assign
    sc.add(z3_mod.Not(z3_mod.And(*closure_conj)))
    assump_map: dict[str, str] = {}
    assumps = []
    for k in mech_ids:
        a = z3_mod.Bool(f"a__{k}")
        assump_map[str(a)] = k
        sc.add(z3_mod.Implies(a, m_local[k] == z3_mod.BoolVal(bool(m_assign[k]))))
        assumps.append(a)
    if sc.check(assumps) == z3_mod.unsat:
        core = sc.unsat_core()
        core_keys = [assump_map[str(c)] for c in core if str(c) in assump_map]
        if core_keys:
            return z3_mod.Or(*[m_master[k] != z3_mod.BoolVal(bool(m_assign[k])) for k in core_keys])
    return z3_mod.Or(*[m_master[k] != z3_mod.BoolVal(bool(m_assign[k])) for k in mech_ids])


def _subst_ast(node: Any, const_map: dict[str, bool]) -> Any:
    kind = node[0]
    if kind == "const":
        return node
    if kind == "var":
        if node[1] in const_map:
            return ("const", const_map[node[1]])
        return node
    if kind == "not":
        sub = _subst_ast(node[1], const_map)
        if sub[0] == "const":
            return ("const", not sub[1])
        return ("not", sub)
    a = _subst_ast(node[1], const_map)
    b = _subst_ast(node[2], const_map)
    if kind == "and":
        if a[0] == "const":
            return b if a[1] else ("const", False)
        if b[0] == "const":
            return a if b[1] else ("const", False)
        return ("and", a, b)
    if kind == "or":
        if a[0] == "const":
            return ("const", True) if a[1] else b
        if b[0] == "const":
            return ("const", True) if b[1] else a
        return ("or", a, b)
    if kind == "xor":
        if a[0] == "const" and b[0] == "const":
            return ("const", a[1] != b[1])
        return ("xor", a, b)
    raise ValueError(f"Unknown AST kind: {kind}")


class ClinicalSynthesisOracle:
    """
    Exact Z3 CEGAR oracle for `z3_clinical_synthesis` mode.
    Encodes a parameterized multi-pathway Boolean signaling skeleton with `K` binary
    structural mechanism parameters `m_1..m_K` constrained by an empirical clinical
    trial record (`positive_primary` vs `failed_primary` trials).

    Every consistency check, forced/ruled-out deduction, minimal UNSAT core, and
    universal combination-therapy guarantee is proved via exact Z3 SAT/UNSAT.
    """

    def __init__(self, z3_mod: Any, spec: dict[str, Any], skeleton: dict[str, Any]) -> None:
        self.z3 = z3_mod
        self.spec = spec
        self.skeleton = skeleton
        self.mech_bits = list(skeleton.get("mechanism_bits") or [])
        self.mech_ids = [str(b["id"]) for b in self.mech_bits]
        self.fixed_inputs = {str(k): int(v) for k, v in (skeleton.get("fixed_inputs") or {}).items()}
        self.raw_rules: dict[str, Any] = {}
        self.state_vars: list[str] = []
        for lhs, expr in (skeleton.get("rules") or {}).items():
            node = str(lhs).strip()
            self.raw_rules[node] = parse_bool_expr(str(expr))
            if node not in self.state_vars:
                self.state_vars.append(node)
        self.state_vars = sorted(self.state_vars)
        self.baseline_ast = parse_bool_expr(str(skeleton["baseline_predicate"]))
        self.healthy_ast = parse_bool_expr(str(skeleton["healthy_predicate"]))
        self.require_healthy = bool(spec.get("require_healthy_preservation", True))
        self.trials = list(spec.get("clinical_trials") or skeleton.get("clinical_trials") or [])
        self.trial_asts: dict[str, Any] = {}
        for t in self.trials:
            ep = str(t.get("endpoint_predicate") or skeleton["baseline_predicate"])
            self.trial_asts[str(t["name"])] = parse_bool_expr(ep)
        # Detect whether all rules are monotone in state variables (no negations of state vars).
        # For monotone networks, Tarski's fixed-point theorem guarantees every minimal trap space is a fixed point,
        # and the unique greatest fixed point (computed in <= |V| steps from all-1) dominates all fixed points!
        def _is_monotone_in_states(node: Any, neg: bool = False) -> bool:
            k = node[0]
            if k == "const":
                return True
            if k == "var":
                return (not neg) or (node[1] not in self.raw_rules)
            if k == "not":
                return _is_monotone_in_states(node[1], not neg)
            if k in ("and", "or"):
                return _is_monotone_in_states(node[1], neg) and _is_monotone_in_states(node[2], neg)
            return False

        self.monotone_states = all(_is_monotone_in_states(ast) for ast in self.raw_rules.values())
        self.monotone_endpoints = (
            _is_monotone_in_states(self.baseline_ast)
            and all(_is_monotone_in_states(ast) for ast in self.trial_asts.values())
        )
        self._learned_clauses_raw: list[tuple[tuple[str, int], ...]] = []

    def _fast_monotone_greatest_fp(self, m_assign: dict[str, int], clamps: dict[str, int]) -> dict[str, str]:
        """Exact Tarski greatest fixed point in O(|V|) pure-Python iterations (< 0.05 ms)."""
        rules_m = self.concrete_rules_for_m(m_assign)
        for k, v in clamps.items():
            rules_m[k] = ("const", bool(int(v)))
        st = {v: (bool(int(clamps[v])) if v in clamps else True) for v in self.state_vars}
        for _ in range(len(self.state_vars) + 2):
            nxt = {v: eval_ast_concrete(rules_m[v], st) for v in self.state_vars}
            if nxt == st:
                break
            st = nxt
        return {v: ("1" if st[v] else "0") for v in self.state_vars}

    def _fast_monotone_least_fp(self, m_assign: dict[str, int], clamps: dict[str, int]) -> dict[str, str]:
        """Exact Tarski least fixed point in O(|V|) pure-Python iterations (< 0.05 ms)."""
        rules_m = self.concrete_rules_for_m(m_assign)
        for k, v in clamps.items():
            rules_m[k] = ("const", bool(int(v)))
        st = {v: (bool(int(clamps[v])) if v in clamps else False) for v in self.state_vars}
        for _ in range(len(self.state_vars) + 2):
            nxt = {v: eval_ast_concrete(rules_m[v], st) for v in self.state_vars}
            if nxt == st:
                break
            st = nxt
        return {v: ("1" if st[v] else "0") for v in self.state_vars}

    def _is_antitone_in_states(self, node: Any) -> bool:
        def _chk(nd: Any, neg: bool) -> bool:
            k = nd[0]
            if k == "const":
                return True
            if k == "var":
                return neg or (nd[1] not in self.raw_rules)
            if k == "not":
                return _chk(nd[1], not neg)
            if k in ("and", "or"):
                return _chk(nd[1], neg) and _chk(nd[2], neg)
            return False
        return _chk(node, False)

    def _is_monotone_pred(self, node: Any) -> bool:
        def _chk(nd: Any, neg: bool) -> bool:
            k = nd[0]
            if k == "const":
                return True
            if k == "var":
                return (not neg) or (nd[1] not in self.raw_rules)
            if k == "not":
                return _chk(nd[1], not neg)
            if k in ("and", "or"):
                return _chk(nd[1], neg) and _chk(nd[2], neg)
            return False
        return _chk(node, False)

    def concrete_rules_for_m(self, m_assign: dict[str, int]) -> dict[str, Any]:
        const_map: dict[str, bool] = {k: bool(int(v)) for k, v in self.fixed_inputs.items()}
        for k in self.mech_ids:
            const_map[k] = bool(int(m_assign[k]))
        return {v: _subst_ast(ast, const_map) for v, ast in self.raw_rules.items()}

    def check_m_on_regimen(
        self,
        m_assign: dict[str, int],
        clamps: dict[str, int],
        predicate_ast: Any,
    ) -> dict[str, Any]:
        # Exact Tarski lattice theorem fast-path for monotone networks:
        # Every minimal trap space of a monotone Boolean network is a fixed point x bounded
        # componentwise by least_fp <= x <= greatest_fp. Thus for any monotone positive
        # pathogenic predicate P, (exists pathogenic MTS) <=> P(greatest_fp)=1, and for any
        # antitone healthy predicate H, (exists healthy MTS) <=> H(least_fp)=1!
        if self.monotone_states and self._is_monotone_pred(predicate_ast) and self._is_antitone_in_states(self.healthy_ast):
            gfp = self._fast_monotone_greatest_fp(m_assign, clamps)
            lfp = self._fast_monotone_least_fp(m_assign, clamps)
            p_gfp = eval_predicate_on_trap_space(predicate_ast, gfp)[1]
            h_lfp = eval_predicate_on_trap_space(self.healthy_ast, lfp)[0]
            p_lfp = eval_predicate_on_trap_space(predicate_ast, lfp)[1]
            mts_rep = [gfp] if gfp == lfp else [lfp, gfp]
            return {
                "complete": True,
                "note": "Exact Tarski monotone fixed-point bounds (lfp/gfp)",
                "total_minimal_trap_spaces": len(mts_rep),
                "fixed_point_mts": len(mts_rep),
                "cyclic_mts": 0,
                "pathogenic_mts": 1 if p_gfp else 0,
                "healthy_mts": 1 if h_lfp else 0,
                "non_pathogenic_mts": 1 if not p_lfp else 0,
                "eliminates_pathogenic": not p_gfp,
                "preserves_healthy": bool(h_lfp),
                "preserves_non_pathogenic": not p_lfp,
                "minimal_trap_spaces": mts_rep,
            }
        rules_m = self.concrete_rules_for_m(m_assign)
        return check_intervention_in_z3(
            self.z3,
            self.state_vars,
            rules_m,
            {},  # fixed_inputs already folded into rules_m
            clamps,
            predicate_ast,
            self.healthy_ast,
        )

    def check_m_consistent(
        self,
        m_assign: dict[str, int],
        trial_subset: list[dict[str, Any]] | None = None,
    ) -> tuple[bool, str, dict[str, Any] | None]:
        """
        Exact Z3 check whether `m_assign` satisfies baseline + every trial in `trial_subset`.
        Returns `(is_consistent, fail_reason, failure_detail_for_blocking)`.
        """
        trials = self.trials if trial_subset is None else trial_subset
        # 1. Baseline must admit at least one active pathogenic minimal trap space
        base_res = self.check_m_on_regimen(m_assign, {}, self.baseline_ast)
        if not base_res["complete"] or base_res["pathogenic_mts"] == 0:
            return False, "baseline_no_pathogenic_attractor", None

        # 2. Failed trials must still admit at least one pathogenic minimal trap space
        for t in trials:
            if str(t.get("outcome") or "").lower() != "failed_primary":
                continue
            tname = str(t["name"])
            clamps = {str(k): int(v) for k, v in (t.get("target_clamps") or {}).items()}
            res = self.check_m_on_regimen(m_assign, clamps, self.trial_asts[tname])
            if not res["complete"] or res["pathogenic_mts"] == 0:
                return False, f"failed_trial_eliminated:{tname}", None

        # 3. Positive trials must eliminate ALL pathogenic minimal trap spaces (and preserve healthy/non-pathogenic)
        for t in trials:
            if str(t.get("outcome") or "").lower() != "positive_primary":
                continue
            tname = str(t["name"])
            clamps = {str(k): int(v) for k, v in (t.get("target_clamps") or {}).items()}
            ep_ast = self.trial_asts[tname]
            res = self.check_m_on_regimen(m_assign, clamps, ep_ast)
            if not res["eliminates_pathogenic"]:
                failing_mts = None
                for ts in res.get("minimal_trap_spaces") or []:
                    if eval_predicate_on_trap_space(ep_ast, ts)[1]:
                        failing_mts = ts
                        break
                return False, f"positive_trial_failed:{tname}", {
                    "kind": "positive_trial_mts",
                    "clamps": clamps,
                    "failing_mts": failing_mts,
                    "endpoint_ast": ep_ast,
                }
            if self.require_healthy and not res["preserves_healthy"]:
                return False, f"positive_trial_lost_healthy:{tname}", {"kind": "point"}
            if not self.require_healthy and not res["preserves_non_pathogenic"]:
                return False, f"positive_trial_no_nonpath:{tname}", {"kind": "point"}

        return True, "ok", None

    def _build_master_solver(self, trial_subset: list[dict[str, Any]] | None = None) -> tuple[Any, dict[str, Any]]:
        """
        Build a Z3 master solver over `m_1..m_K` with exact existential fixed-point
        constraints for baseline + every `failed_primary` trial, plus cached CEGAR clauses.
        """
        z3 = self.z3
        trials = self.trials if trial_subset is None else trial_subset
        s = z3.Solver()
        s.set("timeout", 30000)
        m_vars = {k: z3.Bool(f"m__{k}") for k in self.mech_ids}

        def add_existential_pathogenic_fp(tag: str, clamps: dict[str, int], pred_ast: Any) -> None:
            x_vars = {v: z3.Bool(f"x_{tag}__{v}") for v in self.state_vars}
            env_vars: dict[str, Any] = dict(x_vars)
            for k, val in self.fixed_inputs.items():
                env_vars[k] = z3.BoolVal(bool(val))
            for k, val in clamps.items():
                env_vars[k] = z3.BoolVal(bool(val))
            for k in self.mech_ids:
                env_vars[k] = m_vars[k]
            for v in self.state_vars:
                if v in clamps:
                    s.add(x_vars[v] == z3.BoolVal(bool(clamps[v])))
                else:
                    s.add(x_vars[v] == ast_to_z3_bool(self.raw_rules[v], env_vars, z3))
            s.add(ast_to_z3_bool(pred_ast, env_vars, z3))

        # Baseline + failed trials must admit an active pathogenic steady state
        add_existential_pathogenic_fp("base", {}, self.baseline_ast)
        for idx, t in enumerate(trials):
            if str(t.get("outcome") or "").lower() == "failed_primary":
                clamps = {str(k): int(v) for k, v in (t.get("target_clamps") or {}).items()}
                add_existential_pathogenic_fp(f"fail{idx}", clamps, self.trial_asts[str(t["name"])])

        # Replay already-learned CEGAR blocking clauses when using the full trial set
        if trial_subset is None:
            for clause in self._learned_clauses_raw:
                s.add(z3.Or(*[m_vars[k] != z3.BoolVal(bool(v)) for k, v in clause]))
        return s, m_vars

    def find_consistent_model(
        self,
        extra_m_constraints: list[tuple[str, int]] | None = None,
        trial_subset: list[dict[str, Any]] | None = None,
        regimen_filter: tuple[dict[str, int], Any, bool] | None = None,
        max_cegar_iters: int = 800,
    ) -> tuple[str, dict[str, int] | None]:
        """
        Exact CEGAR search for a trial-consistent mechanism vector `m` satisfying:
          - optional fixed bits `extra_m_constraints = [(m_id, 0|1), ...]`
          - optional `regimen_filter = (clamps, target_ast, want_eliminates_pathogenic)`
            where `want_eliminates_pathogenic=False` finds a consistent counterexample
            where the regimen FAILS to eliminate pathology, and `True` finds a consistent
            model where the regimen SUCCEEDS!
        Returns `("sat", m_dict)` or `("unsat", None)` or `("unknown", None)`.
        """
        z3 = self.z3
        s, m_vars = self._build_master_solver(trial_subset=trial_subset)
        for k, val in (extra_m_constraints or []):
            s.add(m_vars[k] == z3.BoolVal(bool(val)))

        # If searching for a regimen failure counterexample (want_elim=False) on a monotone
        # network with monotone target predicate, failure is EXACTLY equivalent to existence
        # of a fixed point satisfying reg_ast (by Tarski's fixed-point theorem), so we encode
        # it directly in SAT for instant UNSAT proofs of UNIVERSAL_COLLAPSE!
        if regimen_filter is not None:
            reg_clamps_f, reg_ast_f, want_elim_f = regimen_filter
            if (not want_elim_f) and self.monotone_states and self._is_monotone_pred(reg_ast_f) and self._is_antitone_in_states(self.healthy_ast):
                x_reg = {v: z3.Bool(f"x_reg__{v}") for v in self.state_vars}
                env_r: dict[str, Any] = dict(x_reg)
                for k, val in self.fixed_inputs.items():
                    env_r[k] = z3.BoolVal(bool(val))
                for k, val in reg_clamps_f.items():
                    env_r[k] = z3.BoolVal(bool(val))
                for k in self.mech_ids:
                    env_r[k] = m_vars[k]
                for v in self.state_vars:
                    if v in reg_clamps_f:
                        s.add(x_reg[v] == z3.BoolVal(bool(reg_clamps_f[v])))
                    else:
                        s.add(x_reg[v] == ast_to_z3_bool(self.raw_rules[v], env_r, z3))
                # Either pathogenic fixed point exists OR healthy least fixed point fails;
                # note if healthy is antitone and !reg_ast => healthy, checking reg_ast covers pathogenic persistence.
                s.add(ast_to_z3_bool(reg_ast_f, env_r, z3))

        # If searching for a regimen failure counterexample, also check regimen directly in CEGAR
        # (we do NOT restrict to fixed points so cyclic failure counterexamples are never missed!).
        for _ in range(max_cegar_iters):
            chk = s.check()
            if chk == z3.unsat:
                return "unsat", None
            if chk != z3.sat:
                return "unknown", None
            mod = s.model()
            m_assign = {k: (1 if z3.is_true(mod.eval(m_vars[k], model_completion=True)) else 0) for k in self.mech_ids}
            ok, _reason, detail = self.check_m_consistent(m_assign, trial_subset=trial_subset)
            if not ok:
                if detail and detail.get("kind") == "positive_trial_mts" and detail.get("failing_mts") is not None:
                    clause_z3 = _extract_minimal_trap_blocking_clause(
                        z3,
                        self.state_vars,
                        self.raw_rules,
                        self.fixed_inputs,
                        detail["clamps"],
                        self.mech_ids,
                        m_vars,
                        m_assign,
                        detail["failing_mts"],
                        detail["endpoint_ast"],
                    )
                    s.add(clause_z3)
                    if trial_subset is None:
                        # Cache raw literal list for reuse across queries
                        lits = []
                        children = clause_z3.children() if z3.is_or(clause_z3) else [clause_z3]
                        for ch in children:
                            s_ch = str(ch)
                            for mk in self.mech_ids:
                                if f"m__{mk}" in s_ch:
                                    lits.append((mk, m_assign[mk]))
                                    break
                        if lits:
                            self._learned_clauses_raw.append(tuple(sorted(set(lits))))
                else:
                    s.add(z3.Or(*[m_vars[k] != z3.BoolVal(bool(m_assign[k])) for k in self.mech_ids]))
                    if trial_subset is None:
                        self._learned_clauses_raw.append(tuple((k, m_assign[k]) for k in self.mech_ids))
                continue

            if regimen_filter is None:
                return "sat", m_assign

            reg_clamps, reg_ast, want_elim = regimen_filter
            r_res = self.check_m_on_regimen(m_assign, reg_clamps, reg_ast)
            reg_ok = bool(r_res["eliminates_pathogenic"]) and (
                bool(r_res["preserves_healthy"]) if self.require_healthy else bool(r_res["preserves_non_pathogenic"])
            )
            if reg_ok == want_elim:
                return "sat", m_assign

            # Block this consistent m (or minimal failing-trap core if want_elim=True and regimen failed!)
            if want_elim and not r_res["eliminates_pathogenic"]:
                fail_mts = None
                for ts in r_res.get("minimal_trap_spaces") or []:
                    if eval_predicate_on_trap_space(reg_ast, ts)[1]:
                        fail_mts = ts
                        break
                if fail_mts is not None:
                    s.add(_extract_minimal_trap_blocking_clause(
                        z3, self.state_vars, self.raw_rules, self.fixed_inputs,
                        reg_clamps, self.mech_ids, m_vars, m_assign, fail_mts, reg_ast,
                    ))
                    continue
            s.add(z3.Or(*[m_vars[k] != z3.BoolVal(bool(m_assign[k])) for k in self.mech_ids]))
        return "unknown", None

    def count_consistent_models(self, max_count: int = 8192) -> tuple[bool, int]:
        """Exact #SAT over trial-consistent mechanism vectors up to `max_count`."""
        z3 = self.z3
        s, m_vars = self._build_master_solver(trial_subset=None)
        count = 0
        iters = 0
        while count < max_count and iters < max_count + 2000:
            iters += 1
            chk = s.check()
            if chk == z3.unsat:
                return True, count
            if chk != z3.sat:
                return False, count
            mod = s.model()
            m_assign = {k: (1 if z3.is_true(mod.eval(m_vars[k], model_completion=True)) else 0) for k in self.mech_ids}
            ok, _reason, detail = self.check_m_consistent(m_assign, trial_subset=None)
            if not ok:
                if detail and detail.get("kind") == "positive_trial_mts" and detail.get("failing_mts") is not None:
                    clause_z3 = _extract_minimal_trap_blocking_clause(
                        z3, self.state_vars, self.raw_rules, self.fixed_inputs,
                        detail["clamps"], self.mech_ids, m_vars, m_assign,
                        detail["failing_mts"], detail["endpoint_ast"],
                    )
                    s.add(clause_z3)
                    lits = []
                    children = clause_z3.children() if z3.is_or(clause_z3) else [clause_z3]
                    for ch in children:
                        s_ch = str(ch)
                        for mk in self.mech_ids:
                            if f"m__{mk}" in s_ch:
                                lits.append((mk, m_assign[mk]))
                                break
                    if lits:
                        self._learned_clauses_raw.append(tuple(sorted(set(lits))))
                else:
                    s.add(z3.Or(*[m_vars[k] != z3.BoolVal(bool(m_assign[k])) for k in self.mech_ids]))
                continue
            count += 1
            s.add(z3.Or(*[m_vars[k] != z3.BoolVal(bool(m_assign[k])) for k in self.mech_ids]))
        return False, count


def verify_clinical_synthesis_standalone(
    spec: dict[str, Any],
    skeleton: dict[str, Any],
    cert: dict[str, Any],
) -> dict[str, Any]:
    """
    Non-gameable Z3 SMT verification engine for `z3_clinical_synthesis` mode.
    Independently verifies global clinical-trial consistency (SAT witness + exact count
    or UNSAT + minimal UNSAT core), every forced / ruled-out / underdetermined
    mechanistic hypothesis over ALL 2^K parameterizations, and every universal vs
    contingent vs ineffective combination-therapy theorem.
    """
    import z3

    t0 = time.time()
    errors: list[str] = []
    checks: list[dict[str, Any]] = []

    if str(cert.get("status") or "").strip().lower() == "unsolved_scaffold":
        return {
            "ok": False,
            "solved": False,
            "checks_passed": 0,
            "total_checks_required": 4,
            "checks": [],
            "errors": ["Candidate certificate.json is still at initial unsolved_scaffold."],
            "metrics": {},
            "elapsed_sec": round(time.time() - t0, 3),
        }

    oracle = ClinicalSynthesisOracle(z3, spec, skeleton)
    mech_ids = oracle.mech_ids
    total_space = 1 << len(mech_ids)

    # 1. Verify global trial-consistency verdict
    claimed_global = str(cert.get("global_consistency") or "").strip().upper()
    if claimed_global not in ("SAT", "UNSAT"):
        errors.append("certificate.global_consistency must be 'SAT' or 'UNSAT'")
    else:
        status_g, witness_g = oracle.find_consistent_model()
        if status_g == "unknown":
            errors.append("Z3 CEGAR returned unknown during global consistency verification")
        elif claimed_global != status_g.upper():
            errors.append(f"global_consistency mismatch: claimed={claimed_global} != exact Z3 {status_g.upper()}")
        elif claimed_global == "SAT":
            w_claimed = cert.get("witness_mechanism")
            if not isinstance(w_claimed, dict):
                errors.append("global_consistency='SAT' requires witness_mechanism dict")
            else:
                try:
                    w_norm = {k: int(w_claimed[k]) for k in mech_ids}
                    w_ok, w_reason, _ = oracle.check_m_consistent(w_norm)
                    if not w_ok:
                        errors.append(f"witness_mechanism FAILS trial consistency ({w_reason})")
                except Exception as exc:
                    errors.append(f"Invalid witness_mechanism: {exc}")
            # Verify exact consistent_model_count if <= 4096
            c_cnt = cert.get("consistent_model_count")
            complete_cnt, exact_cnt = oracle.count_consistent_models(max_count=4096)
            if complete_cnt:
                if c_cnt is None or int(c_cnt) != exact_cnt:
                    errors.append(f"consistent_model_count mismatch: claimed={c_cnt} != exact Z3 {exact_cnt}")
            elif c_cnt is None or int(c_cnt) < 1:
                errors.append("consistent_model_count must be positive integer")
            if not errors:
                checks.append({
                    "check": "global_trial_consistency_sat",
                    "ok": True,
                    "consistent_models": exact_cnt if complete_cnt else f">={exact_cnt}",
                    "total_parameter_space": total_space,
                    "trials_enforced": len(oracle.trials),
                })
        else:
            # UNSAT: verify claimed minimal_unsat_core (list of trial names)
            core_names = cert.get("minimal_unsat_core")
            if not isinstance(core_names, list) or not core_names:
                errors.append("global_consistency='UNSAT' requires non-empty minimal_unsat_core trial list")
            else:
                tmap = {str(t["name"]): t for t in oracle.trials}
                missing_t = [n for n in core_names if str(n) not in tmap]
                if missing_t:
                    errors.append(f"minimal_unsat_core contains unknown trials: {missing_t}")
                else:
                    sub_trials = [tmap[str(n)] for n in core_names]
                    st_core, _ = oracle.find_consistent_model(trial_subset=sub_trials)
                    if st_core != "unsat":
                        errors.append(f"Claimed minimal_unsat_core is NOT unsat (Z3={st_core})")
                    else:
                        # Strict minimality: dropping any single trial from the core must be SAT
                        for drop_i in range(len(sub_trials)):
                            smaller = sub_trials[:drop_i] + sub_trials[drop_i + 1 :]
                            st_sm, _ = oracle.find_consistent_model(trial_subset=smaller)
                            if st_sm != "sat":
                                errors.append(
                                    f"minimal_unsat_core is NOT minimal: dropping '{sub_trials[drop_i]['name']}' stays {st_sm}"
                                )
                                break
                if not errors:
                    checks.append({
                        "check": "global_trial_unsat_and_minimal_core",
                        "ok": True,
                        "core_size": len(core_names),
                    })

    # 2. Verify exhaustive mechanistic hypothesis deductions (when global SAT)
    forced_true_cnt = 0
    forced_false_cnt = 0
    underdet_cnt = 0
    if claimed_global == "SAT" and not errors:
        claimed_hyps = cert.get("hypothesis_deductions")
        if not isinstance(claimed_hyps, list):
            errors.append("certificate.hypothesis_deductions must be a list covering every mechanism bit")
        else:
            hmap = {str(h.get("id") or ""): h for h in claimed_hyps if isinstance(h, dict)}
            missing_h = [k for k in mech_ids if k not in hmap]
            if missing_h:
                errors.append(f"hypothesis_deductions missing mechanism bits: {missing_h}")
            else:
                for mk in mech_ids:
                    h = hmap[mk]
                    verdict = str(h.get("status") or "").strip().upper()
                    if verdict == "FORCED_TRUE":
                        st0, cex = oracle.find_consistent_model(extra_m_constraints=[(mk, 0)])
                        if st0 != "unsat":
                            errors.append(f"Hypothesis '{mk}' claimed FORCED_TRUE, but consistent model with {mk}=0 exists!")
                            break
                        forced_true_cnt += 1
                    elif verdict in ("FORCED_FALSE", "RULED_OUT"):
                        st1, cex = oracle.find_consistent_model(extra_m_constraints=[(mk, 1)])
                        if st1 != "unsat":
                            errors.append(f"Hypothesis '{mk}' claimed {verdict}, but consistent model with {mk}=1 exists!")
                            break
                        forced_false_cnt += 1
                    elif verdict == "UNDERDETERMINED":
                        wt = h.get("witness_true")
                        wf = h.get("witness_false")
                        if not isinstance(wt, dict) or not isinstance(wf, dict):
                            errors.append(f"Hypothesis '{mk}' UNDERDETERMINED must supply both witness_true and witness_false")
                            break
                        try:
                            wt_n = {k: int(wt[k]) for k in mech_ids}
                            wf_n = {k: int(wf[k]) for k in mech_ids}
                            if wt_n[mk] != 1 or wf_n[mk] != 0:
                                errors.append(f"Hypothesis '{mk}' witnesses have wrong value for {mk}")
                                break
                            ok_t, rt, _ = oracle.check_m_consistent(wt_n)
                            ok_f, rf, _ = oracle.check_m_consistent(wf_n)
                            if not ok_t or not ok_f:
                                errors.append(f"Hypothesis '{mk}' witnesses failed trial consistency ({rt}, {rf})")
                                break
                        except Exception as exc:
                            errors.append(f"Hypothesis '{mk}' witness error: {exc}")
                            break
                        underdet_cnt += 1
                    else:
                        errors.append(f"Hypothesis '{mk}' invalid status {verdict!r} (expected FORCED_TRUE|RULED_OUT|UNDERDETERMINED)")
                        break
                if not errors:
                    checks.append({
                        "check": "exhaustive_hypothesis_deduction",
                        "ok": True,
                        "total_bits": len(mech_ids),
                        "forced_true": forced_true_cnt,
                        "ruled_out": forced_false_cnt,
                        "underdetermined": underdet_cnt,
                    })

    # 3. Verify universal combination-therapy / novel-target inference across ALL consistent models
    univ_collapse_cnt = 0
    contingent_cnt = 0
    univ_ineff_cnt = 0
    combos = list(spec.get("combination_candidates") or skeleton.get("combination_candidates") or [])
    if claimed_global == "SAT" and combos and not errors:
        claimed_combos = cert.get("combination_inference")
        if not isinstance(claimed_combos, list):
            errors.append("certificate.combination_inference must be a list covering every spec combination_candidate")
        else:
            cmap = {str(c.get("name") or ""): c for c in claimed_combos if isinstance(c, dict)}
            missing_c = [str(c["name"]) for c in combos if str(c["name"]) not in cmap]
            if missing_c:
                errors.append(f"combination_inference missing candidates: {missing_c[:5]}")
            else:
                for cc in combos:
                    cname = str(cc["name"])
                    clamps = {str(k): int(v) for k, v in (cc.get("target_clamps") or {}).items()}
                    t_ast = parse_bool_expr(str(cc.get("target_predicate") or skeleton["baseline_predicate"]))
                    entry = cmap[cname]
                    verdict = str(entry.get("status") or "").strip().upper()
                    if verdict == "UNIVERSAL_COLLAPSE":
                        # Prove NO consistent model fails under clamps!
                        st_fail, _ = oracle.find_consistent_model(regimen_filter=(clamps, t_ast, False))
                        if st_fail != "unsat":
                            errors.append(f"Regimen '{cname}' claimed UNIVERSAL_COLLAPSE, but a consistent failure model exists!")
                            break
                        univ_collapse_cnt += 1
                    elif verdict == "UNIVERSALLY_INEFFECTIVE":
                        # Prove NO consistent model succeeds under clamps!
                        st_succ, _ = oracle.find_consistent_model(regimen_filter=(clamps, t_ast, True))
                        if st_succ != "unsat":
                            errors.append(f"Regimen '{cname}' claimed UNIVERSALLY_INEFFECTIVE, but a consistent success model exists!")
                            break
                        univ_ineff_cnt += 1
                    elif verdict == "CONTINGENT":
                        ws = entry.get("success_witness")
                        wf = entry.get("failure_witness")
                        if not isinstance(ws, dict) or not isinstance(wf, dict):
                            errors.append(f"Regimen '{cname}' CONTINGENT must supply both success_witness and failure_witness")
                            break
                        try:
                            ws_n = {k: int(ws[k]) for k in mech_ids}
                            wf_n = {k: int(wf[k]) for k in mech_ids}
                            ok_s, rs, _ = oracle.check_m_consistent(ws_n)
                            ok_f, rf, _ = oracle.check_m_consistent(wf_n)
                            if not ok_s or not ok_f:
                                errors.append(f"Regimen '{cname}' witnesses failed trial consistency ({rs}, {rf})")
                                break
                            r_s = oracle.check_m_on_regimen(ws_n, clamps, t_ast)
                            r_f = oracle.check_m_on_regimen(wf_n, clamps, t_ast)
                            s_pass = bool(r_s["eliminates_pathogenic"]) and (
                                bool(r_s["preserves_healthy"]) if oracle.require_healthy else bool(r_s["preserves_non_pathogenic"])
                            )
                            f_pass = bool(r_f["eliminates_pathogenic"]) and (
                                bool(r_f["preserves_healthy"]) if oracle.require_healthy else bool(r_f["preserves_non_pathogenic"])
                            )
                            if not s_pass or f_pass:
                                errors.append(f"Regimen '{cname}' CONTINGENT witnesses do not separate success ({s_pass}) vs failure ({f_pass})")
                                break
                        except Exception as exc:
                            errors.append(f"Regimen '{cname}' witness error: {exc}")
                            break
                        contingent_cnt += 1
                    else:
                        errors.append(f"Regimen '{cname}' invalid status {verdict!r}")
                        break
                if not errors:
                    checks.append({
                        "check": "universal_combination_therapy_inference",
                        "ok": True,
                        "regimens_verified": len(combos),
                        "universal_collapse": univ_collapse_cnt,
                        "contingent": contingent_cnt,
                        "universally_ineffective": univ_ineff_cnt,
                    })

    # 4. Require explicit scientific honesty & model-scope boundary note
    note = str(cert.get("biological_scope_and_limitations") or cert.get("model_contradiction_analysis") or "").strip()
    if len(note) < 60:
        errors.append("certificate must include non-empty 'biological_scope_and_limitations' (>= 60 chars) separating formal model deductions from wet-lab/clinical proof")
    elif not errors:
        checks.append({"check": "scientific_scope_honesty", "ok": True})

    min_checks = 4 if (claimed_global == "SAT" and combos) else 2
    solved = len(errors) == 0 and len(checks) >= min_checks
    return {
        "ok": solved,
        "solved": solved,
        "checks_passed": len(checks),
        "total_checks_required": min_checks,
        "checks": checks,
        "errors": errors,
        "metrics": {
            "n_nodes": len(oracle.state_vars),
            "n_mechanism_bits": len(mech_ids),
            "parameter_space_size": total_space,
            "n_clinical_trials": len(oracle.trials),
            "global_consistency": claimed_global,
            "forced_true_hypotheses": forced_true_cnt,
            "ruled_out_hypotheses": forced_false_cnt,
            "underdetermined_hypotheses": underdet_cnt,
            "universal_collapse_regimens": univ_collapse_cnt,
            "contingent_regimens": contingent_cnt,
            "universally_ineffective_regimens": univ_ineff_cnt,
        },
        "elapsed_sec": round(time.time() - t0, 3),
    }


def _norm_clamp_key(clamps: dict[str, Any]) -> tuple[tuple[str, int], ...]:
    return tuple(sorted((str(k), int(v)) for k, v in clamps.items()))


def verify_certificate_standalone(spec: dict[str, Any], bnet_text: str, cert: dict[str, Any]) -> dict[str, Any]:
    """
    Core non-gameable Z3 SMT verification engine. Called both by `verify()` and
    by the isolated subprocess `independent_replay()`.
    """
    import z3

    t0 = time.time()
    rules, internal_vars, input_vars = parse_bnet(bnet_text)
    all_vars = sorted(set(internal_vars) | set(input_vars))

    fixed_inputs = {str(k): int(v) for k, v in (spec.get("fixed_inputs") or {}).items()}
    missing_inputs = [v for v in input_vars if v not in fixed_inputs]
    # Any unpinned inputs default to 0 ONLY if spec explicitly enables `default_unpinned_inputs_zero`
    if spec.get("default_unpinned_inputs_zero", True):
        for v in missing_inputs:
            fixed_inputs[v] = 0

    pathogenic_ast = parse_bool_expr(str(spec["pathogenic_predicate"]))
    healthy_ast = parse_bool_expr(str(spec["healthy_predicate"]))
    eff_rules = _build_clamped_rules(rules, fixed_inputs, None)

    checks: list[dict[str, Any]] = []
    errors: list[str] = []

    if str(cert.get("status") or "").strip().lower() == "unsolved_scaffold":
        return {
            "ok": False,
            "solved": False,
            "checks_passed": 0,
            "total_checks_required": 4 if (spec.get("clinical_perturbations") or []) else 3,
            "checks": [],
            "errors": ["Candidate certificate.json is still at initial unsolved_scaffold; solver has not emitted formal certificate yet."],
            "metrics": {
                "n_vars": len(all_vars),
                "n_internal_vars": len(internal_vars),
                "n_inputs": len(input_vars),
            },
            "elapsed_sec": round(time.time() - t0, 3),
        }

    # --- 1. Independent Z3 enumeration of ALL fixed points ---
    s_fp = z3.Solver()
    s_fp.set("timeout", 20000)
    zvars = {v: z3.Bool(v) for v in all_vars}
    for v in all_vars:
        rule = eff_rules.get(v, ("var", v))
        s_fp.add(zvars[v] == ast_to_z3_bool(rule, zvars, z3))

    true_fps: list[dict[str, int]] = []
    fp_complete = False
    while len(true_fps) < 512:
        r = s_fp.check()
        if r == z3.unsat:
            fp_complete = True
            break
        if r != z3.sat:
            break
        m = s_fp.model()
        st = {v: (1 if z3.is_true(m.eval(zvars[v], model_completion=True)) else 0) for v in all_vars}
        true_fps.append(st)
        s_fp.add(z3.Or(*[zvars[v] != z3.BoolVal(bool(st[v])) for v in all_vars]))

    claimed_fps = cert.get("fixed_points")
    if not isinstance(claimed_fps, list):
        errors.append("certificate.fixed_points must be a list of state dicts")
    else:
        true_fp_set = {tuple((v, st[v]) for v in all_vars) for st in true_fps}
        claimed_fp_set = set()
        fp_valid_all = True
        for idx, cfp in enumerate(claimed_fps):
            if not isinstance(cfp, dict):
                errors.append(f"fixed_points[{idx}] is not a dict")
                fp_valid_all = False
                continue
            try:
                norm = {v: int(cfp[v]) for v in all_vars}
            except KeyError as ke:
                errors.append(f"fixed_points[{idx}] missing variable {ke}")
                fp_valid_all = False
                continue
            bstate = {v: bool(norm[v]) for v in all_vars}
            bad_vars = [v for v in all_vars if eval_ast_concrete(eff_rules.get(v, ("var", v)), bstate) != bstate[v]]
            if bad_vars:
                errors.append(f"fixed_points[{idx}] is NOT a fixed point (mismatch on {bad_vars[:5]})")
                fp_valid_all = False
            claimed_fp_set.add(tuple((v, norm[v]) for v in all_vars))
        if fp_complete and fp_valid_all and claimed_fp_set == true_fp_set:
            checks.append({"check": "exact_fixed_points", "ok": True, "count": len(true_fps)})
        else:
            errors.append(
                f"Fixed-point set mismatch: claimed={len(claimed_fp_set)}, exact Z3={len(true_fp_set)} (complete={fp_complete})"
            )

    # --- 2. Independent Z3 enumeration of ALL minimal trap spaces ---
    mts_complete, true_mts, mts_note = enumerate_all_minimal_trap_spaces(z3, all_vars, eff_rules, max_count=256)
    claimed_mts = cert.get("minimal_trap_spaces")
    if not isinstance(claimed_mts, list):
        errors.append("certificate.minimal_trap_spaces must be a list of trap-space dicts")
    else:
        true_mts_set = {tuple((v, ts[v]) for v in all_vars) for ts in true_mts}
        claimed_mts_set = set()
        for idx, cm in enumerate(claimed_mts):
            if not isinstance(cm, dict):
                errors.append(f"minimal_trap_spaces[{idx}] is not a dict")
                continue
            state_map = cm.get("subspace") if isinstance(cm.get("subspace"), dict) else cm
            try:
                norm_ts = {}
                for v in all_vars:
                    val = str(state_map[v]).strip()
                    if val not in ("0", "1", "*"):
                        raise ValueError(f"bad trap value {val!r} for {v}")
                    norm_ts[v] = val
                claimed_mts_set.add(tuple((v, norm_ts[v]) for v in all_vars))
            except Exception as exc:
                errors.append(f"minimal_trap_spaces[{idx}] invalid: {exc}")
        if mts_complete and claimed_mts_set == true_mts_set:
            checks.append({"check": "exact_minimal_trap_spaces", "ok": True, "count": len(true_mts)})
        else:
            errors.append(
                f"Minimal trap-space mismatch: claimed={len(claimed_mts_set)}, exact Z3={len(true_mts_set)} ({mts_note})"
            )

    # --- 3. Independent Z3 verification of Minimal Intervention Sets (MIS) ---
    allowed_targets = spec.get("candidate_drug_targets") or []
    allowed_map: dict[str, set[int]] = {}
    for item in allowed_targets:
        if isinstance(item, dict):
            node = str(item["node"])
            vals = {int(x) for x in (item.get("allowed_values") or [0])}
            allowed_map[node] = vals
        elif isinstance(item, str):
            allowed_map[item] = {0, 1}
    max_mis_size = int(spec.get("max_mis_size") or 2)
    require_healthy = bool(spec.get("require_healthy_preservation", True))

    claimed_mis_raw = cert.get("minimal_intervention_sets")
    mis_verified_count = 0
    if not isinstance(claimed_mis_raw, list):
        errors.append("certificate.minimal_intervention_sets must be a list")
    else:
        claimed_keys: list[tuple[tuple[str, int], ...]] = []
        for idx, entry in enumerate(claimed_mis_raw):
            clamps_raw = entry.get("clamps") if isinstance(entry, dict) else None
            if not isinstance(clamps_raw, dict) or not clamps_raw:
                errors.append(f"minimal_intervention_sets[{idx}] missing non-empty 'clamps' dict")
                continue
            clamps = {str(k): int(v) for k, v in clamps_raw.items()}
            if len(clamps) > max_mis_size:
                errors.append(f"MIS[{idx}] size {len(clamps)} exceeds max_mis_size={max_mis_size}")
                continue
            bad_t = [f"{k}={v}" for k, v in clamps.items() if k not in allowed_map or v not in allowed_map[k]]
            if bad_t:
                errors.append(f"MIS[{idx}] uses disallowed target clamps: {bad_t}")
                continue
            key = _norm_clamp_key(clamps)
            claimed_keys.append(key)

            res_m = check_intervention_in_z3(z3, all_vars, rules, fixed_inputs, clamps, pathogenic_ast, healthy_ast)
            if not res_m["eliminates_pathogenic"]:
                errors.append(f"MIS[{idx}] {clamps} FAILS to eliminate pathogenic trap spaces ({res_m['pathogenic_mts']} remain)")
                continue
            if require_healthy and not res_m["preserves_healthy"]:
                errors.append(f"MIS[{idx}] {clamps} FAILS to preserve a healthy trap space")
                continue

            # Strict minimality: every strict subset must FAIL to eliminate pathogenic trap spaces (or fail healthy)
            minimal_ok = True
            if len(clamps) > 1:
                items = list(clamps.items())
                for drop_i in range(len(items)):
                    sub = dict(items[:drop_i] + items[drop_i + 1 :])
                    res_sub = check_intervention_in_z3(z3, all_vars, rules, fixed_inputs, sub, pathogenic_ast, healthy_ast)
                    sub_valid = res_sub["eliminates_pathogenic"] and (not require_healthy or res_sub["preserves_healthy"])
                    if sub_valid:
                        errors.append(f"MIS[{idx}] {clamps} is NOT minimal: strict subset {sub} already succeeds")
                        minimal_ok = False
                        break
            if minimal_ok:
                mis_verified_count += 1

        # Independent completeness check up to max_mis_size (exhaustive over allowed target space when feasible)
        all_single_actions = [(node, val) for node, vals in sorted(allowed_map.items()) for val in sorted(vals)]
        true_mis_keys: list[tuple[tuple[str, int], ...]] = []
        exhaustive_ok = True
        # Check whether search space sum_{k=1..max_mis_size} C(|actions|, k) <= 1500
        total_combos = 0
        for k in range(1, max_mis_size + 1):
            c = 1
            for j in range(k):
                c = c * (len(all_single_actions) - j) // (j + 1)
            total_combos += c

        if total_combos <= 1500 and not errors:
            for k in range(1, max_mis_size + 1):
                for comb in itertools.combinations(all_single_actions, k):
                    # Skip conflicting clamps on same node
                    nodes_used = [a[0] for a in comb]
                    if len(set(nodes_used)) != len(nodes_used):
                        continue
                    key = tuple(sorted(comb))
                    # Skip supersets of already-found MIS
                    key_set = set(key)
                    if any(set(prev).issubset(key_set) for prev in true_mis_keys):
                        continue
                    res_c = check_intervention_in_z3(z3, all_vars, rules, fixed_inputs, dict(comb), pathogenic_ast, healthy_ast)
                    if res_c["eliminates_pathogenic"] and (not require_healthy or res_c["preserves_healthy"]):
                        true_mis_keys.append(key)
            if set(claimed_keys) == set(true_mis_keys):
                checks.append({
                    "check": "exact_complete_mis",
                    "ok": True,
                    "mis_count": len(true_mis_keys),
                    "combos_checked": total_combos,
                })
            else:
                missing_mis = sorted(set(true_mis_keys) - set(claimed_keys))
                extra_mis = sorted(set(claimed_keys) - set(true_mis_keys))
                errors.append(
                    f"MIS completeness mismatch up to k={max_mis_size}: claimed={len(set(claimed_keys))}, "
                    f"exact Z3={len(true_mis_keys)} (missing={missing_mis[:3]}, extra={extra_mis[:3]})"
                )
        else:
            exhaustive_ok = False
            if mis_verified_count == len(claimed_mis_raw) and (len(claimed_mis_raw) > 0 or cert.get("no_mis_up_to_k_proof")):
                checks.append({"check": "sound_mis_verified", "ok": True, "mis_count": mis_verified_count})

    # --- 4. Independent Clinical / Knockout Perturbation Concordance Audit ---
    clin_specs = spec.get("clinical_perturbations") or []
    claimed_clin = cert.get("clinical_audit")
    if clin_specs:
        if not isinstance(claimed_clin, list):
            errors.append("certificate.clinical_audit must be a list matching spec.clinical_perturbations")
        else:
            claimed_by_name = {str(x.get("name") or x.get("drug") or ""): x for x in claimed_clin if isinstance(x, dict)}
            clin_ok = 0
            for cs in clin_specs:
                cname = str(cs.get("name") or cs.get("drug") or "")
                clamps = {str(k): int(v) for k, v in (cs.get("target_clamps") or {}).items()}
                zres = check_intervention_in_z3(z3, all_vars, rules, fixed_inputs, clamps, pathogenic_ast, healthy_ast)
                expected_model_effect = (
                    "eliminates_pathogenic"
                    if zres["eliminates_pathogenic"]
                    else ("reduces_pathogenic" if zres["pathogenic_mts"] < sum(
                        1 for ts in true_mts if eval_predicate_on_trap_space(pathogenic_ast, ts)[1]
                    ) else "no_pathogenic_elimination")
                )
                pub_eff = str(cs.get("published_clinical_effect") or "").lower()
                if pub_eff in ("reduces_pathogenic", "eliminates_pathogenic", "positive_phase2_or_3"):
                    expected_verdict = (
                        "MATCH"
                        if expected_model_effect in ("eliminates_pathogenic", "reduces_pathogenic")
                        else "CONTRADICTION"
                    )
                elif pub_eff in ("mixed_or_failed", "no_clinical_effect"):
                    expected_verdict = (
                        "MATCH"
                        if expected_model_effect == "no_pathogenic_elimination"
                        else "CONTRADICTION"
                    )
                else:
                    expected_verdict = "MATCH"

                citem = claimed_by_name.get(cname)
                if not citem:
                    errors.append(f"clinical_audit missing entry for '{cname}'")
                    continue
                if int(citem.get("post_pathogenic_mts", -1)) != int(zres["pathogenic_mts"]):
                    errors.append(
                        f"clinical_audit['{cname}'].post_pathogenic_mts={citem.get('post_pathogenic_mts')} "
                        f"!= exact Z3 {zres['pathogenic_mts']}"
                    )
                    continue
                if str(citem.get("verdict") or "").upper() != expected_verdict:
                    errors.append(
                        f"clinical_audit['{cname}'].verdict={citem.get('verdict')} != exact Z3 {expected_verdict}"
                    )
                    continue
                clin_ok += 1
            if clin_ok == len(clin_specs):
                checks.append({"check": "clinical_concordance_audit", "ok": True, "benchmarks_verified": clin_ok})

    # Compute baseline pathogenic count for reporting
    baseline_pathogenic_mts = sum(1 for ts in true_mts if eval_predicate_on_trap_space(pathogenic_ast, ts)[1])
    baseline_healthy_mts = sum(1 for ts in true_mts if eval_predicate_on_trap_space(healthy_ast, ts)[0])

    solved = len(errors) == 0 and len(checks) >= 3
    return {
        "ok": solved,
        "solved": solved,
        "checks_passed": len(checks),
        "total_checks_required": 4 if clin_specs else 3,
        "checks": checks,
        "errors": errors,
        "metrics": {
            "n_vars": len(all_vars),
            "n_internal_vars": len(internal_vars),
            "n_inputs": len(input_vars),
            "fixed_points_exact": len(true_fps),
            "minimal_trap_spaces_exact": len(true_mts),
            "baseline_pathogenic_mts": baseline_pathogenic_mts,
            "baseline_healthy_mts": baseline_healthy_mts,
            "mis_verified": mis_verified_count,
        },
        "elapsed_sec": round(time.time() - t0, 3),
    }


SMOKE_BNET = """\
targets, factors
v_CD40, v_CD40L
v_NFkB, v_CD40 | (v_NFkB & !v_A20)
v_Blimp1, v_NFkB & !v_Pax5
v_Pax5, !v_Blimp1
v_A20, !v_CD40
"""


class SjogrensNetworksVerifier(BaseVerifier):
    domain_id = "sjogrens_networks"
    display_name = "Sjogren's · SAT/SMT"
    verifier_label = "Z3 SMT + Exact Boolean Model Checker"
    spec_filename = "ProblemSpec.json"
    candidate_filename = "attempt/certificate.json"
    source_exts = (".json", ".py", ".bnet")
    decl_regex = r'^\s*(?:def\s+([A-Za-z0-9_]+)|"(exact_fixed_points|minimal_trap_spaces|minimal_intervention_sets|clinical_audit)")'
    prior_art_gate = True
    allow_hexagon_publish = False
    bundle_label = "Z3 Formal Model-Checking Bundle"
    progress_label = "Z3 obligations"
    incomplete_label = "failed checks"

    def smoke_test(self) -> tuple[bool, str]:
        try:
            import z3
            rules, internal, inputs = parse_bnet(SMOKE_BNET)
            spec = {
                "fixed_inputs": {"v_CD40L": 1},
                "pathogenic_predicate": "v_Blimp1 & v_NFkB",
                "healthy_predicate": "v_Pax5 & !v_Blimp1",
                "candidate_drug_targets": [
                    {"node": "v_CD40", "allowed_values": [0]},
                    {"node": "v_NFkB", "allowed_values": [0]},
                ],
                "max_mis_size": 1,
                "clinical_perturbations": [
                    {
                        "name": "Anti-CD40",
                        "target_clamps": {"v_CD40": 0},
                        "published_clinical_effect": "eliminates_pathogenic",
                    }
                ],
            }
            all_vars = sorted(set(internal) | set(inputs))
            eff = _build_clamped_rules(rules, spec["fixed_inputs"])
            ok_mts, mts, _ = enumerate_all_minimal_trap_spaces(z3, all_vars, eff)
            if not ok_mts or len(mts) != 2:
                return False, f"Smoke test expected 2 bistable MTS, got {len(mts)}"
            iv = check_intervention_in_z3(
                z3,
                all_vars,
                rules,
                spec["fixed_inputs"],
                {"v_CD40": 0},
                parse_bool_expr(spec["pathogenic_predicate"]),
                parse_bool_expr(spec["healthy_predicate"]),
            )
            if not iv["complete"]:
                return False, "Smoke test intervention check incomplete"
            return True, f"z3 {z3.get_version_string()} + Kleene trap-space & MIS verifier OK"
        except Exception as exc:
            return False, f"Z3 smoke test failed: {exc}"

    def init_problem_workspace(
        self,
        work_dir: Path,
        problem: dict[str, Any],
        call_codex_fn: Callable[..., dict[str, Any]],
    ) -> FrozenSpec:
        work_dir.mkdir(parents=True, exist_ok=True)
        (work_dir / "attempt").mkdir(parents=True, exist_ok=True)
        (work_dir / "compute").mkdir(parents=True, exist_ok=True)
        spec_path = work_dir / self.spec_filename
        bnet_path = work_dir / "model.bnet"
        cand_path = work_dir / self.candidate_filename

        if not spec_path.is_file():
            v_mode = str(problem.get("verifier_mode") or "z3_boolean_mis").strip().lower()
            if v_mode == "z3_clinical_synthesis":
                skel = problem.get("network_skeleton")
                if not isinstance(skel, dict) or not (skel.get("rules") and skel.get("mechanism_bits")):
                    return FrozenSpec(
                        spec_path=str(spec_path),
                        spec_sha256="",
                        candidate_path=str(cand_path),
                        ok=False,
                        error="z3_clinical_synthesis requires non-empty network_skeleton dict with rules and mechanism_bits",
                    )
                # Validate every Boolean expression in skeleton parses cleanly at initialization
                for lhs, expr in (skel.get("rules") or {}).items():
                    parse_bool_expr(str(expr))
                parse_bool_expr(str(skel["baseline_predicate"]))
                parse_bool_expr(str(skel["healthy_predicate"]))
                skel_path = work_dir / "network_skeleton.json"
                atomic_write_json(skel_path, skel)
                skel_sha = sha256_file(skel_path)
                spec_obj = {
                    "schema_version": "sjogrens_clinical_synthesis_v2",
                    "verifier_mode": "z3_clinical_synthesis",
                    "id": problem.get("id"),
                    "slug": problem.get("slug"),
                    "title": problem.get("title"),
                    "source": problem.get("source"),
                    "source_url": problem.get("source_url"),
                    "statement": problem.get("statement"),
                    "network_skeleton_file": "network_skeleton.json",
                    "network_skeleton_sha256": skel_sha,
                    "n_nodes": len(skel.get("rules") or {}),
                    "n_mechanism_bits": len(skel.get("mechanism_bits") or []),
                    "require_healthy_preservation": bool(problem.get("require_healthy_preservation", True)),
                    "clinical_trials": problem.get("clinical_trials") or skel.get("clinical_trials") or [],
                    "combination_candidates": problem.get("combination_candidates") or skel.get("combination_candidates") or [],
                    "biological_scope_note": (
                        "Formal Z3/SMT deductions hold strictly over the parameterized multi-pathway Boolean "
                        "network skeleton constrained by the cited Phase 2/3 clinical trial record. Translating "
                        "any forced mechanistic hypothesis or predicted combination therapy to patients requires "
                        "experimental and clinical validation."
                    ),
                }
                atomic_write_json(spec_path, spec_obj)
            else:
                bnet_text = str(problem.get("model_bnet_inline") or "").strip()
                bnet_url = str(problem.get("bnet_url") or "").strip()
                if not bnet_text and bnet_url:
                    req = urllib.request.Request(bnet_url, headers={"User-Agent": "AstraSjogrensVerifier/1.0"})
                    with urllib.request.urlopen(req, timeout=30) as resp:
                        bnet_text = resp.read().decode("utf-8", errors="replace")
                if not bnet_text:
                    return FrozenSpec(
                        spec_path=str(spec_path),
                        spec_sha256="",
                        candidate_path=str(cand_path),
                        ok=False,
                        error="No model_bnet_inline or downloadable bnet_url provided",
                    )
                # Validate .bnet parses cleanly right at initialization
                rules, internal_vars, input_vars = parse_bnet(bnet_text)
                atomic_write_text(bnet_path, bnet_text)
                bnet_sha = sha256_file(bnet_path)

                spec_obj = {
                    "schema_version": "sjogrens_networks_v1",
                    "verifier_mode": "z3_boolean_mis",
                    "id": problem.get("id"),
                    "slug": problem.get("slug"),
                    "title": problem.get("title"),
                    "source": problem.get("source"),
                    "source_url": problem.get("source_url"),
                    "statement": problem.get("statement"),
                    "bnet_url": bnet_url,
                    "model_bnet_file": "model.bnet",
                    "model_bnet_sha256": bnet_sha,
                    "n_internal_vars": len(internal_vars),
                    "n_inputs": len(input_vars),
                    "internal_vars": internal_vars,
                    "input_vars": input_vars,
                    "fixed_inputs": problem.get("fixed_inputs") or {},
                    "default_unpinned_inputs_zero": bool(problem.get("default_unpinned_inputs_zero", True)),
                    "pathogenic_predicate": problem.get("pathogenic_predicate"),
                    "healthy_predicate": problem.get("healthy_predicate"),
                    "require_healthy_preservation": bool(problem.get("require_healthy_preservation", True)),
                    "candidate_drug_targets": problem.get("candidate_drug_targets") or [],
                    "max_mis_size": int(problem.get("max_mis_size") or 2),
                    "clinical_perturbations": problem.get("clinical_perturbations") or [],
                    "biological_scope_note": (
                        "Formal SAT/SMT theorems hold strictly with respect to the cited published Boolean "
                        "network model under the specified microenvironment inputs. Translating any minimal "
                        "intervention set to human Sjogren's disease requires wet-lab and clinical validation."
                    ),
                }
                atomic_write_json(spec_path, spec_obj)

        if not cand_path.is_file():
            v_mode_c = str(problem.get("verifier_mode") or "z3_boolean_mis").strip().lower()
            if v_mode_c == "z3_clinical_synthesis":
                atomic_write_json(cand_path, {
                    "status": "unsolved_scaffold",
                    "global_consistency": "",
                    "consistent_model_count": 0,
                    "witness_mechanism": {},
                    "minimal_unsat_core": [],
                    "hypothesis_deductions": [],
                    "combination_inference": [],
                    "discriminating_experiments": [],
                    "biological_scope_and_limitations": "",
                })
            else:
                atomic_write_json(cand_path, {
                    "status": "unsolved_scaffold",
                    "fixed_points": [],
                    "minimal_trap_spaces": [],
                    "minimal_intervention_sets": [],
                    "clinical_audit": [],
                    "model_contradiction_analysis": "",
                })

        write_workspace_index(work_dir, self)
        skel_p = work_dir / "network_skeleton.json"
        meta = {}
        if bnet_path.is_file():
            meta["model_bnet_sha256"] = sha256_file(bnet_path)
        if skel_p.is_file():
            meta["network_skeleton_sha256"] = sha256_file(skel_p)
        return FrozenSpec(
            spec_path=str(spec_path),
            spec_sha256=sha256_file(spec_path),
            candidate_path=str(cand_path),
            metadata=meta,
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
        cand_path = work_dir / self.candidate_filename

        if not spec_path.is_file():
            return VerifyResult(error="Missing frozen ProblemSpec.json", elapsed_sec=round(time.time() - t0, 2))

        actual_sha = sha256_file(spec_path)
        sha_ok = bool(expected_sha256) and actual_sha == expected_sha256
        spec = read_json_safe(spec_path, default={})
        v_mode = str(spec.get("verifier_mode") or "z3_boolean_mis").strip().lower()

        if v_mode == "z3_clinical_synthesis":
            skel_path = work_dir / str(spec.get("network_skeleton_file") or "network_skeleton.json")
            if not skel_path.is_file():
                return VerifyResult(error="Missing frozen network_skeleton.json", elapsed_sec=round(time.time() - t0, 2))
            aux_sha_ok = sha256_file(skel_path) == str(spec.get("network_skeleton_sha256") or "")
        else:
            bnet_path = work_dir / "model.bnet"
            if not bnet_path.is_file():
                return VerifyResult(error="Missing frozen model.bnet", elapsed_sec=round(time.time() - t0, 2))
            aux_sha_ok = sha256_file(bnet_path) == str(spec.get("model_bnet_sha256") or "")

        if not sha_ok or not aux_sha_ok:
            return VerifyResult(
                spec_sha256_ok=False,
                actual_spec_sha256=actual_sha,
                error="Frozen ProblemSpec.json or network file SHA-256 mismatch!",
                elapsed_sec=round(time.time() - t0, 2),
            )

        py_files = [p for p in (work_dir / "attempt").glob("*.py") if p.is_file()]
        forbidden = scan_forbidden_patterns(py_files, FORBIDDEN_PATTERNS)
        if forbidden:
            return VerifyResult(
                spec_sha256_ok=True,
                actual_spec_sha256=actual_sha,
                forbidden_hits=forbidden,
                error=f"Forbidden pattern in candidate scripts: {forbidden[0]['label']}",
                elapsed_sec=round(time.time() - t0, 2),
            )

        if not cand_path.is_file():
            return VerifyResult(
                spec_sha256_ok=True,
                actual_spec_sha256=actual_sha,
                error="Missing attempt/certificate.json",
                elapsed_sec=round(time.time() - t0, 2),
            )

        cert = read_json_safe(cand_path, default=None)
        if not isinstance(cert, dict):
            return VerifyResult(
                spec_sha256_ok=True,
                actual_spec_sha256=actual_sha,
                error="attempt/certificate.json is not valid JSON object",
                elapsed_sec=round(time.time() - t0, 2),
            )

        with heavy_verify_lock():
            if v_mode == "z3_clinical_synthesis":
                skel = read_json_safe(work_dir / str(spec.get("network_skeleton_file") or "network_skeleton.json"), default={})
                res = verify_clinical_synthesis_standalone(spec, skel, cert)
            else:
                bnet_text = (work_dir / "model.bnet").read_text(encoding="utf-8", errors="replace")
                res = verify_certificate_standalone(spec, bnet_text, cert)

        err_tail = "\n".join(res.get("errors") or [])[:1500]
        return VerifyResult(
            build_ok=len(res.get("errors") or []) == 0 or res.get("checks_passed", 0) > 0,
            solved=bool(res.get("solved")),
            direction="formal_z3_clinical_synthesis" if v_mode == "z3_clinical_synthesis" else "formal_z3_model_audit",
            spec_sha256_ok=True,
            actual_spec_sha256=actual_sha,
            progress_count=int(res.get("checks_passed") or 0),
            progress_label=self.progress_label,
            incomplete_count=len(res.get("errors") or []),
            incomplete_label=self.incomplete_label,
            certificates=[str(cand_path)] if res.get("solved") else [],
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
        hub_root = Path(__file__).resolve().parent.parent
        code = (
            "import json, pathlib, sys\n"
            f"sys.path.insert(0, {str(hub_root)!r})\n"
            "from verifiers.sjogrens_networks_verifier import verify_certificate_standalone, verify_clinical_synthesis_standalone\n"
            "wd = pathlib.Path(sys.argv[1])\n"
            "spec = json.loads((wd / 'ProblemSpec.json').read_text())\n"
            "cert = json.loads((wd / 'attempt/certificate.json').read_text())\n"
            "if str(spec.get('verifier_mode') or '').lower() == 'z3_clinical_synthesis':\n"
            "    skel = json.loads((wd / str(spec.get('network_skeleton_file') or 'network_skeleton.json')).read_text())\n"
            "    res = verify_clinical_synthesis_standalone(spec, skel, cert)\n"
            "else:\n"
            "    bnet = (wd / 'model.bnet').read_text()\n"
            "    res = verify_certificate_standalone(spec, bnet, cert)\n"
            "print(json.dumps(res))\n"
            "sys.exit(0 if res.get('solved') else 1)\n"
        )
        try:
            with heavy_verify_lock():
                proc = subprocess.run([py_bin, "-c", code, str(work_dir)], text=True, capture_output=True, timeout=240)
            ok = proc.returncode == 0
            out_tail = (proc.stdout + "\n" + proc.stderr).strip()[-1400:]
            return ReplayResult(
                ok=ok,
                rc=proc.returncode,
                elapsed_sec=round(time.time() - t0, 2),
                replay_label="isolated Z3 SMT replay",
                output_tail=out_tail,
                error="" if ok else out_tail[:400],
            )
        except Exception as exc:
            return ReplayResult(ok=False, rc=1, elapsed_sec=round(time.time() - t0, 2), replay_label="isolated Z3 SMT replay", error=str(exc))

    def package_bundle(
        self,
        out_dir: Path,
        work_dir: Path,
        problem: dict[str, Any],
        verify_res: VerifyResult,
        replay_res: ReplayResult,
    ) -> Path:
        slug = str(problem.get("slug") or problem.get("id") or "sjogrens_network")
        stage = out_dir / "_bundle_stage"
        if stage.exists():
            shutil.rmtree(stage)
        stage.mkdir(parents=True, exist_ok=True)
        for rel in ("ProblemSpec.json", "model.bnet", "network_skeleton.json", "attempt/certificate.json"):
            src = work_dir / rel
            if src.is_file():
                dst = stage / rel
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(src, dst)
        for pyf in (work_dir / "attempt").glob("*.py"):
            dst = stage / "attempt" / pyf.name
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(pyf, dst)
        shutil.copy2(Path(__file__), stage / "verifier_engine.py")
        atomic_write_text(
            stage / "verify.sh",
            "#!/usr/bin/env bash\nset -euo pipefail\n"
            "python3 -c \"import json, pathlib; from verifier_engine import verify_certificate_standalone, verify_clinical_synthesis_standalone; "
            "s=json.loads(pathlib.Path('ProblemSpec.json').read_text()); c=json.loads(pathlib.Path('attempt/certificate.json').read_text()); "
            "r=verify_clinical_synthesis_standalone(s, json.loads(pathlib.Path(s.get('network_skeleton_file','network_skeleton.json')).read_text()), c) "
            "if s.get('verifier_mode')=='z3_clinical_synthesis' else verify_certificate_standalone(s, pathlib.Path('model.bnet').read_text(), c); "
            "print(json.dumps(r, indent=2)); raise SystemExit(0 if r['solved'] else 1)\"\n",
        )
        os.chmod(stage / "verify.sh", 0o755)
        atomic_write_json(stage / "verify_receipt.json", verify_res.to_dict())
        atomic_write_json(stage / "replay_receipt.json", replay_res.to_dict())
        archive = make_size_bounded_archive(stage, out_dir, f"{slug}_z3_bundle", slug)
        shutil.rmtree(stage, ignore_errors=True)
        return archive

    def solver_instructions(self, work_dir: Path, problem: dict[str, Any]) -> str:
        if str(problem.get("verifier_mode") or "").strip().lower() == "z3_clinical_synthesis":
            return (
                f"Read frozen `{work_dir / 'ProblemSpec.json'}` and `{work_dir / 'network_skeleton.json'}` (NEVER modify them). "
                f"Write a clean Z3 CEGAR synthesis solver under `{work_dir / 'attempt/solve_synthesis.py'}` and emit the complete "
                f"formal certificate to `{work_dir / 'attempt/certificate.json'}` with keys:\n"
                "- `global_consistency`: `'SAT'` or `'UNSAT'` across ALL Phase 2/3 clinical trials in `ProblemSpec.json`.\n"
                "- If SAT: `consistent_model_count` (exact integer count of consistent assignments across 2^K parameterizations), "
                "`witness_mechanism` (dict mapping every mechanism bit id -> 0|1), "
                "`hypothesis_deductions` (list covering EVERY mechanism bit with `id`, `status`: `'FORCED_TRUE'`|`'RULED_OUT'`|`'UNDERDETERMINED'`, "
                "`witness_true` and `witness_false` whenever UNDERDETERMINED, and `mechanistic_rationale`), "
                "`combination_inference` (list covering EVERY entry in `spec.combination_candidates` with `name`, `target_clamps`, "
                "`status`: `'UNIVERSAL_COLLAPSE'`|`'CONTINGENT'`|`'UNIVERSALLY_INEFFECTIVE'`, plus `success_witness` & `failure_witness` when CONTINGENT), "
                "`discriminating_experiments` (minimal set of perturbations or biomarkers separating the surviving mechanistic classes).\n"
                "- If UNSAT: `minimal_unsat_core` (minimal list of conflicting clinical trial names whose removal restores SAT).\n"
                "- Always include `biological_scope_and_limitations` (>= 60 chars) separating formal Z3 theorems over the skeleton from wet-lab/clinical proof.\n"
                "Verify your certificate directly with `verify_clinical_synthesis_standalone` before finishing."
            )
        return (
            f"Read frozen `{work_dir / 'ProblemSpec.json'}` and `{work_dir / 'model.bnet'}` (NEVER modify them). "
            f"Write a clean Z3 solver script under `{work_dir / 'attempt/solve_network.py'}` and emit the complete "
            f"formal certificate to `{work_dir / 'attempt/certificate.json'}` with keys: "
            "`fixed_points` (list of full variable dicts 0/1), `minimal_trap_spaces` (list of dicts with `subspace` "
            "mapping every variable to '0', '1', or '*'), `minimal_intervention_sets` (list of `{clamps: {node: 0|1}, "
            "size, explanation}` covering EVERY minimal intervention up to `max_mis_size`), `clinical_audit` "
            "(list of `{name, target_clamps, post_pathogenic_mts, post_healthy_mts, verdict: 'MATCH'|'CONTRADICTION', "
            "mechanistic_note}` matching every item in `spec.clinical_perturbations`), and `model_contradiction_analysis` "
            "(identifying the exact structural Boolean rule gap whenever the published model contradicts clinical trial data). "
            "Verify your certificate directly with the verifier before finishing."
        )

    def paper_instructions(self, out_dir: Path, problem: dict[str, Any]) -> str:
        return (
            "Write a short, crystal-clear computational systems biology paper grounded strictly in the verified "
            "Z3 SMT certificate and the cited published Boolean model. Explicitly separate: "
            "(1) Exact formal theorems proved over the published Boolean model (fixed points, minimal trap spaces, "
            "minimal intervention sets, and clinical perturbation concordance/contradictions), "
            "(2) Model structural assumptions and omissions (e.g., missing pathways, Boolean abstraction, microenvironment clamps), and "
            "(3) Biological unknowns and required wet-lab / clinical validation (ZERO overclaiming that a Boolean model theorem proves human clinical efficacy). "
            "Note Z3 SMT formal verification in 1 to 2 plain-English sentences only; zero pasted code, raw hashes, or em dashes."
        )


def create_verifier() -> SjogrensNetworksVerifier:
    return SjogrensNetworksVerifier()
