#!/usr/bin/env bash
set -euo pipefail
lake exe cache get || true
lake build Problems.BernsteinStiefelDualRate.Statement Problems.BernsteinStiefelDualRate.Proof
lake env leanchecker Problems.BernsteinStiefelDualRate.Proof
cat << 'EOF' > /tmp/check_BernsteinStiefelDualRate.lean
import Problems.BernsteinStiefelDualRate.Statement
import Problems.BernsteinStiefelDualRate.Proof
#check (BernsteinStiefelDualRate.solved_positive : BernsteinStiefelDualRate.TargetConjecture)
#print axioms BernsteinStiefelDualRate.solved_positive
EOF
lake env lean /tmp/check_BernsteinStiefelDualRate.lean
rm -f /tmp/check_BernsteinStiefelDualRate.lean
