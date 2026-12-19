#!/usr/bin/env bash
set -euo pipefail
lake exe cache get || true
lake build Problems.WedgeWinding.Statement Problems.WedgeWinding.Proof
lake env leanchecker Problems.WedgeWinding.Proof
cat << 'EOF' > /tmp/check_WedgeWinding.lean
import Problems.WedgeWinding.Statement
import Problems.WedgeWinding.Proof
#check (WedgeWinding.solved_counterexample : WedgeWinding.¬ WedgeWinding.TargetConjecture)
#print axioms WedgeWinding.solved_counterexample
EOF
lake env lean /tmp/check_WedgeWinding.lean
rm -f /tmp/check_WedgeWinding.lean
