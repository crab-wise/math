#!/usr/bin/env bash
set -euo pipefail
lake exe cache get || true
lake build Problems.RobeyThreeClassInterval.Statement Problems.RobeyThreeClassInterval.Proof
lake env leanchecker Problems.RobeyThreeClassInterval.Proof
cat << 'EOF' > /tmp/check_RobeyThreeClassInterval.lean
import Problems.RobeyThreeClassInterval.Statement
import Problems.RobeyThreeClassInterval.Proof
#check (RobeyThreeClassInterval.solved_positive : RobeyThreeClassInterval.TargetConjecture)
#print axioms RobeyThreeClassInterval.solved_positive
EOF
lake env lean /tmp/check_RobeyThreeClassInterval.lean
rm -f /tmp/check_RobeyThreeClassInterval.lean
