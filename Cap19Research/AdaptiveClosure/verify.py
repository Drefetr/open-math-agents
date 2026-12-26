"""Compile the standalone extension from scratch using Lean134's dependencies."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = (
    "Trace19", "Touch", "WeightedTouch", "Prefix19", "Untouched",
    "VariableCost", "Schedule", "Revenue", "BareLoad", "Terminal",
    "Comparison19", "Order147",
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(*cmd):
    result = subprocess.run(cmd, cwd=ROOT / "lean", stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    print(result.stdout.rstrip(), flush=True)
    result.check_returncode()
    return result.stdout


def build(output, deps, replay):
    for name in ("AdaptiveCap", "CompareInfra", "CompareGraph", "WitnessProject"):
        if not (deps / (name + ".olean")).is_file():
            raise FileNotFoundError(f"Missing {name}.olean in {deps}. Build Lean134 first.")
    search = [str(output), str(deps)]
    search.extend(str(Path(s).resolve()) for s in os.getenv("LEAN_PATH", "").split(os.pathsep) if s)
    os.environ["LEAN_PATH"] = os.pathsep.join(search)
    if "version 4.33.1," not in run("lean", "--version"):
        raise RuntimeError("Use the Lean134 toolchain")
    for name in MODULES:
        print("Checking", name, flush=True)
        file = name + ".lean"
        log = run("lean", "-j1", "-o", str(output / (name + ".olean")), file)
        count = (ROOT / "lean" / file).read_text(encoding="utf-8").count("#print axioms ")
        reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)
        if not count or count != len(reports) or "warning:" in log:
            raise RuntimeError(f"{name} has warnings or missing axiom reports")
        for report in reports:
            if not {s.strip() for s in report.split(",")} <= ALLOWED:
                raise RuntimeError(f"Unexpected axioms in {name}: {report}")
    if replay:
        for name in MODULES:
            msg = run("leanchecker", "-v", name)
            if f"replaying {name}" not in msg:
                raise RuntimeError(f"No replay for {name}")
    print(f"Passed {len(MODULES)} modules" + (" including leanchecker replay" if replay else ""))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--deps", type=Path, required=True, help="Lean134 project build directory")
    parser.add_argument("--replay", action="store_true", help="also run leanchecker on each module")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="adaptive19-") as output:
        build(Path(output), args.deps.resolve(), args.replay)
