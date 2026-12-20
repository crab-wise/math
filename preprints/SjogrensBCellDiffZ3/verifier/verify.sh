#!/usr/bin/env bash
set -euo pipefail
python3 -c "import json, pathlib; from verifier_engine import verify_certificate_standalone; r=verify_certificate_standalone(json.loads(pathlib.Path('ProblemSpec.json').read_text()), pathlib.Path('model.bnet').read_text(), json.loads(pathlib.Path('attempt/certificate.json').read_text())); print(json.dumps(r, indent=2)); raise SystemExit(0 if r['solved'] else 1)"
