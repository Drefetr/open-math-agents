#!/usr/bin/env python3
"""Independent hash/source/log verifier for the fresh Order67G11TwentyFive build.

Order67G11Evidence.py intentionally accepts only approved audit targets.  This
scoped verifier checks the narrow endpoint closure separately: frozen source
snapshot, imports, dependency keys, object/log hashes, absence of errors or
sorryAx in every module log, and the exact two endpoint signatures and axiom
reports printed in logs/Order67G11TwentyFive.log.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
import Order67G11Rebuild as base  # noqa: E402

ENDPOINT_TYPES = {
    "Erdos151.Order67.safe_fourteen_of_at_most_twenty_five_high":
        "Erdos151.Order67.safe_fourteen_of_at_most_twenty_five_high"
        " {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4)"
        " (hc : highCount G ≤ 25) : ∃ T, 14 ≤ T.card ∧ Safe G T",
    "Erdos151.Order67.transversal_of_at_most_twenty_five_high":
        "Erdos151.Order67.transversal_of_at_most_twenty_five_high"
        " {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4)"
        " (hc : highCount G ≤ 25) : G.cliqueTransversalNumber ≤ 53",
}
ALLOWED = ["propext", "Classical.choice", "Quot.sound"]


def require(cond, reason):
    if not cond:
        raise SystemExit(reason)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--build", type=Path, required=True)
    ap.add_argument("--reductions", type=Path, required=True)
    ap.add_argument("--output", type=Path)
    args = ap.parse_args()
    build = args.build.resolve()
    manifest_path = build / "manifest.json"
    manifest = json.loads(manifest_path.read_text("utf-8"))
    require(manifest["target"] == "Order67G11TwentyFive", "Wrong target for narrow verifier")
    rev = manifest["revision"]
    require(re.fullmatch(r"[0-9a-f]{40}", rev), "Expected full revision")
    sources, deps = base.snapshot(rev, args.reductions.resolve(), manifest["target"])
    require(set(sources) == set(manifest["modules"]),
            "Source inventory differs from manifest modules")
    version = {k: manifest[k] for k in
               ("version", "formal_revision", "official_problem_sha256",
                "mathlib_sha256", "options")}
    base_key = base.digest(json.dumps(version, sort_keys=True).encode())
    verified = {}
    total_seconds = 0.0
    for name, (path, data) in sources.items():
        ent = manifest["modules"][name]
        require(ent["returncode"] == 0, f"Nonzero build result in {name}")
        require(ent["source"] == base.digest(data) and ent["imports"] == deps[name],
                f"Source/import mismatch at {name}")
        verified[name] = base.digest(
            (base_key + name + base.digest(data) +
             "".join(verified[d] for d in deps[name])).encode())
        require(verified[name] == ent["key"], f"Dependency key mismatch at {name}")
        obj = build / "obj" / path.with_suffix(".olean")
        require(obj.is_file() and base.digest(obj.read_bytes()) == ent.get("object"),
                f"Object hash mismatch at {name}")
        log = build / "logs" / (name + ".log")
        log_bytes = log.read_bytes()
        require(base.digest(log_bytes) == ent.get("log"), f"Log hash mismatch at {name}")
        require(b"sorryAx" not in log_bytes and b"error:" not in log_bytes,
                f"Unexpected sorryAx/error in {name} log")
        total_seconds += float(ent.get("seconds", 0.0))

    target_log = (build / "logs" / "Order67G11TwentyFive.log").read_text("utf-8-sig")
    flat = " ".join(target_log.replace("\r", "").split())
    for name, expected in ENDPOINT_TYPES.items():
        require(expected in flat, f"Missing or changed signature in target log: {name}")
        report = f"'{name}' depends on axioms: [{', '.join(ALLOWED)}]"
        require(report in flat, f"Missing expected axiom report for {name}")
        require(f"'{name}' depends on axioms: [propext, sorryAx" not in flat,
                f"sorryAx in endpoint report for {name}")
    summary = {
        "revision": rev,
        "target": manifest["target"],
        "modules": len(sources),
        "reductions": sum(1 for n in sources if n.startswith("OMAReductions.")),
        "all_returncodes_zero": True,
        "all_source_key_object_log_hashes_match": True,
        "no_sorryAx_or_error_in_module_logs": True,
        "manifest_sha256": hashlib.sha256(manifest_path.read_bytes()).hexdigest(),
        "sum_module_seconds": round(total_seconds, 3),
        "endpoint_types": ENDPOINT_TYPES,
        "endpoint_axioms": {name: ALLOWED for name in ENDPOINT_TYPES},
    }
    text = json.dumps(summary, indent=2, ensure_ascii=False) + "\n"
    if args.output:
        args.output.write_text(text, encoding="utf-8")
    print(text, end="")


if __name__ == "__main__":
    main()
