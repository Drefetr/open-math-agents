"""Compile only the signing package, then check the independent client reports."""

import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter

ROOT = Path(__file__).resolve().parents[2]
PACKAGE = Path("order67_lean/reduction")
LEAN = os.environ.get("LEAN", "lean")
REVISION = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MODULES = (
    "Basic", "Degrees", "Signing", "TwoTriangles", "Deletion", "Completion",
    "Finite", "Stages", "Host", "Invariants", "Presentation", "NormalForm", "Sanity",
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PREFIX = "Erdos151.Order67.Reduction."


def verify_reports(log):
    source = (ROOT / PACKAGE / "Consumer.lean").read_text(encoding="utf-8")
    wanted = re.findall(r"^#print axioms (\S+)$", source, re.M)
    reports = re.findall(
        r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])$",
        log, re.M,
    )
    if "reduce67" not in wanted or [n for n, _ in reports] != [PREFIX + n for n in wanted]:
        raise SystemExit("Missing, unexpected or out-of-order axiom reports")
    for name, values in reports:
        axioms = {x.strip() for x in values.split(",") if x.strip()}
        if not axioms <= ALLOWED:
            raise SystemExit(f"Unexpected axioms for {name} {axioms - ALLOWED}")
    print(f"Checked {len(reports)} axiom reports including reduce67")


def main():
    version = subprocess.check_output([LEAN, "--version"], cwd=ROOT, text=True)
    print(version.strip())
    if "version 4.33.1," not in version or REVISION not in version:
        raise SystemExit("Expected release Lean 4.33.1 at " + REVISION)
    start = perf_counter()
    with TemporaryDirectory(prefix="order67-reduction-") as tmp:
        out = Path(tmp).resolve()
        (out / PACKAGE).mkdir(parents=True)
        env = dict(os.environ, LEAN_PATH=str(out))
        for module in (*MODULES, "Consumer"):
            src = PACKAGE / (module + ".lean")
            cmd = [LEAN, "-j1", "-s65536", "-DwarningAsError=true", "--root=" + str(ROOT)]
            if module != "Consumer":
                cmd += ["-o", str(out / src.with_suffix(".olean"))]
            cmd.append(str(src))
            t = perf_counter()
            run = subprocess.run(cmd, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT, encoding="utf-8")
            print(f"{module:16} {perf_counter() - t:.3f} s")
            if run.stdout:
                print(run.stdout, end="")
            if run.returncode:
                sys.exit(run.returncode)
            if module == "Consumer":
                verify_reports(run.stdout)
    print(f"Total {perf_counter() - start:.3f} s")


if __name__ == "__main__":
    main()
