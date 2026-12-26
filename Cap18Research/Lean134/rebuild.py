#!/usr/bin/env python3
"""Build the standalone Lean sources with a pinned Mathlib on LEAN_PATH."""
import argparse
import graphlib
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import time

root = Path(__file__).resolve().parent
os.chdir(root)
parser = argparse.ArgumentParser()
parser.add_argument("--resume", action="store_true",
                    help="reuse successful steps of this same build")
parser.add_argument("--target", default="Audit",
                    help="e.g. Adaptive19, Cap18Gate, Endpoint or Audit")
parser.add_argument("--output", default="build", type=Path)
args = parser.parse_args()
out = args.output.resolve()
out.mkdir(exist_ok=True, parents=True)
os.environ["LEAN_PATH"] = str(out) + os.pathsep + os.environ.get("LEAN_PATH", "")
version = subprocess.check_output(["lean", "--version"], text=True).strip()
print(version, flush=True)
if "version 4.33.1," not in version:
    sys.exit("Use the toolchain specified in lean-toolchain")
def source(m):
    return Path(m.replace(".", "/") + ".lean")
def digest(s):
    return hashlib.sha256(s).hexdigest()
deps = {}
def walk(m):
    if m in deps:
        return
    file = source(m)
    if not file.is_file():
        if m.partition(".")[0] in {"Init", "Mathlib", "Std", "Lean"}:
            return
        raise FileNotFoundError(str(file))
    deps[m] = re.findall(r"^(?:public\s+)?import\s+([A-Za-z0-9_.]+)", file.read_text(encoding="utf-8"), re.M)
    for d in deps[m]:
        walk(d)
walk(args.target)
keys = {}
plan = graphlib.TopologicalSorter({m: [d for d in ds if d in deps] for m, ds in deps.items()})
for i, m in enumerate(plan.static_order(), 1):
    src = source(m)
    dest = out / src.with_suffix(".olean")
    dest.parent.mkdir(exist_ok=True, parents=True)
    log = dest.with_suffix(".log")
    stamp = dest.with_suffix(".sha256")
    key = digest(src.read_bytes() + version.encode() + "".join(keys.get(d,"") for d in deps[m]).encode())
    keys[m] = key
    if args.resume and m != args.target and stamp.is_file() and dest.is_file():
        if stamp.read_text() == key + " " + digest(dest.read_bytes()):
            continue
    print(f"[{i}/{len(deps)}] {m}", flush=True)
    start = time.monotonic()
    stamp.unlink(missing_ok=True)
    p = subprocess.run(["lean", "-j1", "-o", str(dest), str(src)],
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log.write_bytes(p.stdout)
    data = p.stdout.decode("utf-8", "replace")
    if p.returncode or "sorryAx" in data or "declaration uses 'sorry'" in data:
        print(data, flush=True)
        sys.exit(f"Failed at {m} (exit {p.returncode}). See {log}")
    if m == args.target:
        print(data)
    stamp.write_text(key + " " + digest(dest.read_bytes()))
    print(f"  OK in {time.monotonic()-start:.1f}s", flush=True)
if args.target == "Audit":
    checks = re.findall(r"depends on axioms:\s*\[([^]]*)\]", data)
    assert len(checks) == 11 and all(
        set(re.split(r",\s*", c.strip()))
        <= {"propext", "Classical.choice", "Quot.sound"} for c in checks), data
    subprocess.run([sys.executable, "-B", "ReplayPrices19.py"], check=True)
print("Checked", args.target)
