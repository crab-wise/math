#!/usr/bin/env bash
set -euo pipefail
lake exe cache get || true
lake build Problems.BuchananDepth2NTKCurves.Statement Problems.BuchananDepth2NTKCurves.Proof
lake env leanchecker Problems.BuchananDepth2NTKCurves.Proof
cat << 'EOF' > /tmp/check_BuchananDepth2NTKCurves.lean
import Problems.BuchananDepth2NTKCurves.Statement
import Problems.BuchananDepth2NTKCurves.Proof
#check (BuchananDepth2NTKCurves.solved_positive : BuchananDepth2NTKCurves.TargetConjecture)
#print axioms BuchananDepth2NTKCurves.solved_positive
EOF
lake env lean /tmp/check_BuchananDepth2NTKCurves.lean
rm -f /tmp/check_BuchananDepth2NTKCurves.lean
