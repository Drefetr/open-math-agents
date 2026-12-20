"""Serial Init-only rebuild, projection regeneration and price mutation test."""
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

import extract

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LEAN = os.environ.get("LEAN", "lean")
PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
TARGET = "order67_lean.pathrank.Consumer"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = """prescribed_rank PathCore.price_bound PathCore.pivot18 PathCore.pivot19
checked Chart.accepted Chart.transfer large_net cancel endpoints elevenData noDrop
lightCovered individual rankBound atLeast18 skipMiddle exclude16 exclude18
firstBand secondBand rankOfBands rankOfTables""".split()
FLAGS = ["-j1", "-s65536", "-DwarningAsError=true"]


def closure():
    files = {}

    def visit(module):
        if module == "Init" or module in files:
            return
        if not module.startswith("order67_lean."):
            raise SystemExit("Unexpected dependency " + module)
        src = ROOT / (module.replace(".", "/") + ".lean")
        for dep in re.findall(r"^import\s+([\w.]+)", src.read_text(encoding="utf8"), re.M):
            visit(dep)
        files[module] = src

    visit(TARGET)
    if set(HERE.glob("*.lean")) - set(files.values()):
        raise SystemExit("Unreachable proof file")
    return files


def digest(path):
    return sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def verify(files):
    pinned = set()
    for line in (HERE / "inputs.sha256").read_text(encoding="utf8").splitlines():
        hash_value, rel = line.split("  ")
        path = ROOT / rel
        if path in pinned or digest(path) != hash_value:
            raise SystemExit("Changed or duplicate input " + rel)
        pinned.add(path)
    if set(files.values()) - {p for p in files.values() if p.parent == HERE} - pinned:
        raise SystemExit("Incomplete dependency pin")
    if HERE / "Data.lean" not in pinned or HERE / "extract.py" not in pinned:
        raise SystemExit("Missing projection pin")
    print("Verified", len(pinned), "LF-normalised SHA-256 hashes", flush=True)
    if extract.generate() != (HERE / "Data.lean").read_text(encoding="utf8"):
        raise SystemExit("Stale data projection")


def audit(src, log):
    reports = re.findall(
        r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])$",
        log, re.M)
    if len(reports) != len(re.findall(r"^#print axioms ", src.read_text(encoding="utf8"), re.M)):
        raise SystemExit("Missing axiom report in " + src.name)
    for name, names in reports:
        extra = {s.strip() for s in names.split(",") if s.strip()} - ALLOWED
        if extra:
            raise SystemExit(f"{name} has unexpected axioms {extra}")
    if src == HERE / "Consumer.lean":
        if [n for n, _ in reports] != ["Erdos151.Order67.PathRank." + n for n in EXPECTED]:
            raise SystemExit("Unexpected consumer reports")
        print(log, end="")
    return len(reports)


def mutation(tmp, env):
    # A tight order-eight seed with all eight positions heavy.
    source = (HERE / "Seeds.lean").read_text(encoding="utf8")
    check = """
open Erdos151.Order67.PathRank
example : (Group.mk [216,224,224,33,33,30,7,7] [25,41,49,193,38,56] [255]).check = true :=
  by decide +kernel
"""
    path = tmp / "TestPrice.lean"
    target = "j = p then 8 else 0"
    if source.count(target) != 1:
        raise SystemExit("Price target missing")
    for change in [False, True]:
        text = source.replace(target, "j = p then 7 else 0") if change else source
        path.write_text(text + check, encoding="utf8")
        run = subprocess.run([LEAN, *FLAGS, path.name], cwd=tmp, env=env,
                             text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if not change:
            run.check_returncode()
        elif not (run.returncode and "Tactic `decide` proved" in run.stdout and "is false" in run.stdout):
            raise SystemExit("Missing expected price rejection\n" + run.stdout)
    print("Tight seed accepted at 8 and mutation to 7 rejected")


def main():
    if not __debug__ or sys.version_info < (3, 10):
        raise SystemExit("Use Python 3.10+ with assertions")
    start = monotonic()
    version = subprocess.check_output([LEAN, "--version"], text=True)
    if PIN not in version or "version 4.33.1," not in version:
        raise SystemExit("Expected Lean 4.33.1 at " + PIN)
    print(version.strip())
    files = closure()
    verify(files)
    print(f"Input checks and regeneration {monotonic()-start:.2f}s", flush=True)
    with TemporaryDirectory(prefix="pathrank-") as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        mutation(Path(tmp), env)
        count = 0
        begin = monotonic()
        for module, src in files.items():
            t = monotonic()
            obj = Path(tmp) / src.relative_to(ROOT).with_suffix(".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            run = subprocess.run([LEAN, *FLAGS, "--root=" + str(ROOT), "-o", str(obj),
                                  str(src.relative_to(ROOT))], cwd=ROOT, env=env, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(f"{monotonic()-t:7.2f}s  {module}", flush=True)
            if run.returncode:
                print(run.stdout)
                run.check_returncode()
            count += audit(src, run.stdout)
        print(f"Checked {len(files)} modules and {count} reports in {monotonic()-begin:.2f}s")
    print(f"Total {monotonic()-start:.2f}s")


if __name__ == "__main__":
    main()
