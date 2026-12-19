"""Focused Lean 4.33.1 check. Only private output directories and Init are used."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PACKAGE = HERE.relative_to(ROOT)
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
SLICES = ["H38", "H37", "H39", "H36", "H35", "H40"]


def pins(lean):
    manifest = json.loads((HERE.parent / "build/dependency_manifest.json").read_bytes())
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    print(version, flush=True)
    tool, formal = manifest["toolchain"], manifest["formal_conjectures"]
    if not ("version 4.33.1," in version and LEAN in version and
            tool["lean_commit"] == LEAN and tool["lean_version"] == "4.33.1" and
            formal["revision"] == FC and formal["packages"]["mathlib"] == MATHLIB):
        raise SystemExit("Pin mismatch")


def reports(log):
    source = (HERE / "Diagnostics.lean").read_text(encoding="utf-8")
    wanted = re.findall(r"^#print axioms (\S+)$", source, re.M)
    got = re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*"
                     r"\[([^\]]*)\])$", log, re.M)
    prefix = "Erdos151.Order67.Partition."
    if "Round17.exclude" not in wanted or [name for name,_ in got] != [prefix+n for n in wanted]:
        raise SystemExit("Incomplete or mismatched axiom audit")
    for name, items in got:
        unexpected = {a.strip() for a in items.split(",") if a.strip()} - ALLOWED
        if unexpected:
            raise SystemExit(f"{name} has unexpected axioms {unexpected}")
    print("Passed", len(wanted), "transitive axiom reports")


def verify(lean, out):
    pins(lean)
    (out / PACKAGE).mkdir(parents=True)
    subprocess.run([sys.executable, "-B", HERE / "Extract.py", out], check=True)
    for name in ["Transfer", *SLICES]:
        src = name + ".lean"
        if (out / src).read_bytes() != (HERE / src).read_bytes():
            raise SystemExit("Generated data changed in " + src)
    subprocess.run([sys.executable, "-B", HERE / "Audit.py"], check=True)
    env = dict(os.environ, LEAN_PATH=str(out))

    def build(name):
        start = perf_counter()
        cmd = [lean, "-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true",
               "--root=" + str(ROOT)]
        if name not in ("Consumer", "Diagnostics", "Negative"):
            cmd += ["-o", str(out / PACKAGE / (name+".olean"))]
        cmd += [str(PACKAGE / (name+".lean"))]
        run = subprocess.run(cmd, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, encoding="utf-8")
        print(f"{name:14} {perf_counter()-start:.3f} s", flush=True)
        if run.stdout:
            print(run.stdout, end="", flush=True)
        if run.returncode:
            raise SystemExit(f"Failed in {name}, exit status {run.returncode}")
        if name == "Diagnostics":
            reports(run.stdout)

    for name in "Mask Chain Table Block Accounting Transfer Pilot Negative".split():
        build(name)
    for name in SLICES:
        build(name)
    for name in "Checkpoint Advance Stages38 Final39 Partition Consumer Diagnostics".split():
        build(name)
    print("Private object bytes", sum(p.stat().st_size for p in out.rglob("*.olean")))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=os.environ.get("LEAN", "lean"))
    args = parser.parse_args()
    compiler = shutil.which(args.lean)
    if not compiler:
        raise SystemExit("Pass --lean with the path to Lean 4.33.1")
    t = perf_counter()
    with TemporaryDirectory(prefix="order67-partition-") as tmp:
        verify(str(Path(compiler).absolute()), Path(tmp).resolve())
    print(f"Total {perf_counter()-t:.3f} s")
