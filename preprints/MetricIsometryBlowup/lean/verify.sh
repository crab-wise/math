#!/usr/bin/env bash
set -euo pipefail
lake exe cache get || true
lake build Problems.MetricIsometryBlowup.Statement Problems.MetricIsometryBlowup.Proof
lake env leanchecker Problems.MetricIsometryBlowup.Proof
cat << 'EOF' > /tmp/check_MetricIsometryBlowup.lean
import Problems.MetricIsometryBlowup.Statement
import Problems.MetricIsometryBlowup.Proof
#check (MetricIsometryBlowup.solved_positive : MetricIsometryBlowup.TargetConjecture)
#print axioms MetricIsometryBlowup.solved_positive
EOF
lake env lean /tmp/check_MetricIsometryBlowup.lean
rm -f /tmp/check_MetricIsometryBlowup.lean
