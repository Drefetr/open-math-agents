"""Check only the Init-based witness package and its published dependencies."""

from collections import Counter
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter


ROOT = Path(__file__).resolve().parents[2]
REDUCTION = Path("order67_lean/reduction")
WITNESS = Path("order67_lean/witness")
BASE = ("Basic", "Degrees", "Signing", "TwoTriangles", "Deletion", "Completion",
        "Finite", "Stages", "Host", "Invariants", "Presentation")
PROOFS = ("Basic", "Restriction", "Counting", "Restore", "SmallLink", "Core")
TESTS = ("Cycle", "Boundary")
PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PREFIX = "Erdos151.Order67.WitnessCore."


def check_reports(log):
    declarations = []
    for module in PROOFS + TESTS:
        source = (ROOT / WITNESS / (module + ".lean")).read_text(encoding="utf-8")
        namespace = PREFIX + ("Tests." if module in TESTS else "")
        declarations.extend(namespace + name for name in re.findall(
            r"^(?:noncomputable )?(?:def|theorem) (\w+)", source, re.M))
    reports = re.findall(
        r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])$",
        log, re.M)
    if not declarations or [name for name, _ in reports] != declarations:
        raise SystemExit("Missing, reordered or unexpected transitive axiom reports")
    totals = Counter()
    for name, values in reports:
        axioms = {x.strip() for x in values.split(",") if x.strip()}
        if not axioms <= ALLOWED:
            raise SystemExit(f"Unexpected axioms for {name} {axioms - ALLOWED}")
        totals[", ".join(sorted(axioms)) or "none"] += 1
    print(f"Verified {len(reports)} reports")
    for group, count in totals.items():
        print(f"{count:3d}  {group}")


def main():
    lean = os.environ.get("LEAN", "lean")
    version = subprocess.check_output([lean, "--version"], cwd=ROOT, text=True)
    print(version.strip())
    if "version 4.33.1," not in version or PIN not in version:
        raise SystemExit("Expected Lean 4.33.1 at " + PIN)
    start = perf_counter()
    with TemporaryDirectory(prefix="order67-witness-") as directory:
        out = Path(directory).resolve()
        env = dict(os.environ, LEAN_PATH=str(out))
        for package, modules in ((REDUCTION, BASE),
                                 (WITNESS, PROOFS + TESTS + ("Consumer", "Diagnostics"))):
            (out / package).mkdir(parents=True)
            for module in modules:
                source = package / (module + ".lean")
                command = [lean, "-j1", "-s65536", "-DwarningAsError=true", "--root=" + str(ROOT)]
                if module not in ("Consumer", "Diagnostics"):
                    command += ["-o", str(out / source.with_suffix(".olean"))]
                t = perf_counter()
                run = subprocess.run(command + [str(source)], cwd=ROOT, env=env,
                                     stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                     encoding="utf-8")
                print(f"{str(source):44} {perf_counter() - t:.3f} s", flush=True)
                if run.stdout:
                    print(run.stdout, end="")
                if run.returncode:
                    raise SystemExit(run.returncode)
                if module == "Diagnostics":
                    check_reports(run.stdout)
    print(f"Total {perf_counter() - start:.3f} s")


if __name__ == "__main__":
    main()
