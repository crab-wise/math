#!/usr/bin/env bash
set -euo pipefail
lake exe cache get || true
lake build Problems.CesistaStiefelAltProj.Statement Problems.CesistaStiefelAltProj.Proof
lake env leanchecker Problems.CesistaStiefelAltProj.Proof
cat << 'EOF' > /tmp/check_CesistaStiefelAltProj.lean
import Problems.CesistaStiefelAltProj.Statement
import Problems.CesistaStiefelAltProj.Proof
#check (CesistaStiefelAltProj.solved_positive : CesistaStiefelAltProj.TargetConjecture)
#print axioms CesistaStiefelAltProj.solved_positive
EOF
lake env lean /tmp/check_CesistaStiefelAltProj.lean
rm -f /tmp/check_CesistaStiefelAltProj.lean
