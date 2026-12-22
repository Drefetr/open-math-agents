"""Verify the archived formulas and restore the reference LRAT traces."""

import argparse
import gzip
import hashlib
import json
from pathlib import Path


def verify(data: bytes, record: dict, name: str) -> bytes:
    if len(data) != record["bytes"] or hashlib.sha256(data).hexdigest() != record["sha256"]:
        raise SystemExit(f"Artifact mismatch: {name}")
    return data


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    archive = Path(__file__).resolve().parent
    manifest = json.loads((archive / "manifest.json").read_text(encoding="utf-8"))
    for case in manifest["cases"]:
        stem = case["name"]
        cnf = f"{stem}.cnf"
        lrat = f"{stem}.lrat"
        stored_trace = f"{lrat}.gz"
        formula = verify((archive / cnf).read_bytes(), case["dimacs"], cnf)
        encoded = verify((archive / stored_trace).read_bytes(), case["gzip"], stored_trace)
        trace = verify(gzip.decompress(encoded), case["lrat"], lrat)
        (args.output / cnf).write_bytes(formula)
        (args.output / lrat).write_bytes(trace)
    print(f"Verified and unpacked {len(manifest['cases'])} cases")


if __name__ == "__main__":
    main()
