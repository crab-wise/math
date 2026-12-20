#!/usr/bin/env bash
set -euo pipefail
lake exe cache get || true
lake build Problems.RobeyTriangleRobustOpt.Statement Problems.RobeyTriangleRobustOpt.Proof
lake env leanchecker Problems.RobeyTriangleRobustOpt.Proof
cat << 'EOF' > /tmp/check_RobeyTriangleRobustOpt.lean
import Problems.RobeyTriangleRobustOpt.Statement
import Problems.RobeyTriangleRobustOpt.Proof
#check (RobeyTriangleRobustOpt.solved_counterexample : RobeyTriangleRobustOpt.¬ RobeyTriangleRobustOpt.TargetConjecture)
#print axioms RobeyTriangleRobustOpt.solved_counterexample
EOF
lake env lean /tmp/check_RobeyTriangleRobustOpt.lean
rm -f /tmp/check_RobeyTriangleRobustOpt.lean
