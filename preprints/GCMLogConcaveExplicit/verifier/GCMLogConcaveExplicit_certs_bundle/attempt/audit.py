"""Enclose the signed derivatives of the submitted measure at the submitted time."""
from dataclasses import replace
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import spec_encoder as verifier


def audit():
    params = verifier.load_spec()
    data = verifier.read_json(HERE / "boxes.json")
    witness = verifier.parse_witness(data, params)
    bits = params["arb_precision_bits"]
    output = {}
    with verifier.ctx.workprec(bits):
        verifier.certify_log_concavity(witness)
        for m in range(params["min_derivative_order"], witness.m + 1):
            signed = -verifier.violation_margin(replace(witness, m=m))
            lo = int((signed.lower()*10**6).floor().unique_fmpz())
            hi = int((signed.upper()*10**6).ceil().unique_fmpz())
            output[str(m)] = [lo, hi]
    return dict(precision_bits=bits, s0=data['s0'],
                quantity="10^6 * (-1)^m * H_nu^(m)(s0)",
                inclusive_bounds_by_order=output)


if __name__ == "__main__":
    print(json.dumps(audit(), indent=2))
