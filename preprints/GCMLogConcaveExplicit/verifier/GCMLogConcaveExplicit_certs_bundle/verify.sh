#!/usr/bin/env bash
set -euo pipefail
DIR="$(cd "$(dirname "$0")" && pwd)"
PY="${ASTRA_VERIFIER_PYTHON:-/home/exedev/verifier-hub/venv/bin/python3}"
[ -x "$PY" ] || PY="python3"
TOOLS="${ASTRA_VERIFIER_TOOLS_DIR:-/home/exedev/verifier-hub/tools}"
cd "$DIR"
"$PY" spec_encoder.py --self-check
ASTRA_ARB_PREC=256 "$PY" spec_encoder.py --verify-arb attempt/boxes.json
echo "ALL EXACT CERTIFICATE CHECKS PASSED"
