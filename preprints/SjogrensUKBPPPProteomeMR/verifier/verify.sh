#!/usr/bin/env bash
set -euo pipefail
python3 -c "import json, pathlib; from verifier_engine import verify_genetics_outputs; r=verify_genetics_outputs(pathlib.Path('.'), json.loads(pathlib.Path('ProblemSpec.json').read_text())); print(json.dumps(r, indent=2)); raise SystemExit(0 if r['solved'] else 1)"
