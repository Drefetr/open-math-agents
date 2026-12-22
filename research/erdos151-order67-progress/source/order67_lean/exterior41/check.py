"""Focused Lean 4.33.1 verification, plus a small exact arithmetic cross-check."""

from collections import Counter
from itertools import combinations_with_replacement
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter


ROOT = Path(__file__).resolve().parents[2]
LEAN = os.environ.get("LEAN", "lean")
PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
BASE = ("Basic", "Degrees", "Signing", "TwoTriangles", "Deletion", "Completion",
        "Finite", "Stages", "Host", "Invariants", "Presentation")
WITNESS = ("Basic", "Restriction", "Counting", "Restore", "SmallLink", "Core")
PROOFS = ("Selection", "Sums", "Contacts", "Comparison", "Twelve", "Arithmetic",
          "Private", "Edges", "Prescription", "Scores", "Triangles", "Elimination", "Rank", "Transfer",
          "Induced", "Exterior41")
PREFIX = "Erdos151.Order67.Exterior41."
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def profiles():
    # Independent numerical check. The Lean derivation handles neighbours
    # of degree 13 too, before excluding those roots by the ordinary bound.
    special = {8: [21], 9: [18, 26, 30], 10: [24, 30, 33, 35], 11: [22, 26]}
    bonus = {(9, 11): 3, (10, 6): 3, (10, 5): 5}
    observed = []
    for d, top in enumerate([17, 13, 8, 5, 2, 0], 8):
        admitted = []
        for deg in combinations_with_replacement(range(8, 13), d):
            s = sum(deg) - 8*d
            slots = [min(14-d, 13-p) for p in deg]
            for z in range(top+1):
                q, b = 41-z, sum(slots)
                if top-z < len(special.get(d, [])):
                    b = min(b, special[d][top-z])
                if (d, z) in bonus:
                    b = min(b, sum(min(i, 3) for i in slots) + bonus[d, z])
                if (d, z) == (12, 2):
                    b = min(b, 22)
                if max(q, 2*q-b) <= 5*d-s:
                    admitted.append(s)
                    a, j, k = [deg.count(i) for i in (10, 11, 12)]
                    assert d != 9 or s != 15 or j+k == 0
                    assert d != 10 or s != 13 or j+k == 0 or a+2*j+3*k <= 3
                    assert d != 11 or s+j+2*k <= 12
                    assert d*(d-8)-s >= 13*(d-8)-19
                    break
        observed.append((len(admitted), max(admitted, default=-1)))
    assert observed == [(231, 15), (218, 15), (158, 13), (104, 12), (12, 4), (0, -1)]
    print("Feasible multiset counts and maxima at d = 8..13", observed)


def targets():
    for mod in (*PROOFS, "Boundary"):
        source = (ROOT / "order67_lean/exterior41" / (mod + ".lean")).read_text("utf-8")
        prefix = "Tests." if mod == "Boundary" else ""
        for name in re.findall(r"^(?:noncomputable )?(?:abbrev|def|theorem|structure) (\w+)",
                               source, re.M):
            yield prefix + name


def check_reports(output):
    expected = [PREFIX + name for name in targets()]
    reports = re.findall(
        r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])$",
        output, re.M)
    if PREFIX + "reduced_range" not in expected or [n for n, _ in reports] != expected:
        raise SystemExit("Missing, reordered or unexpected axiom reports")
    groups = Counter()
    for name, axioms in reports:
        actual = {s.strip() for s in axioms.split(",") if s.strip()}
        if not actual <= ALLOWED:
            raise SystemExit(f"Unexpected axioms at {name} {actual - ALLOWED}")
        groups[", ".join(sorted(actual)) or "none"] += 1
    print("Checked", len(expected), "axiom reports", dict(groups))


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    version = subprocess.check_output([LEAN, "--version"], cwd=ROOT, text=True).strip()
    print(version)
    if "version 4.33.1," not in version or PIN not in version:
        raise SystemExit("Expected Lean 4.33.1 at " + PIN)
    start = perf_counter()
    profiles()
    with TemporaryDirectory(prefix="order67-exterior41-") as tmp:
        out = Path(tmp).resolve()
        env = dict(os.environ, LEAN_PATH=str(out))
        for package, modules in (("reduction", BASE), ("witness", WITNESS),
                                 ("exterior41", (*PROOFS, "Boundary", "Consumer", "Diagnostics"))):
            path = Path("order67_lean") / package
            (out / path).mkdir(parents=True)
            for mod in modules:
                src = path / (mod + ".lean")
                cmd = [LEAN, "-j1", "-s65536", "-DwarningAsError=true", "--root=" + str(ROOT)]
                if mod not in ("Consumer", "Diagnostics"):
                    cmd += ["-o", str(out / src.with_suffix(".olean"))]
                t = perf_counter()
                run = subprocess.run(cmd + [str(src)], cwd=ROOT, env=env, stdout=subprocess.PIPE,
                                     stderr=subprocess.STDOUT, encoding="utf-8")
                print(f"{package}/{mod:18} {perf_counter()-t:.3f} s", flush=True)
                if run.returncode or mod != "Diagnostics":
                    print(run.stdout, end="")
                if run.returncode:
                    raise SystemExit(run.returncode)
                if mod == "Diagnostics":
                    check_reports(run.stdout)
    print(f"Total {perf_counter()-start:.3f} s")


if __name__ == "__main__":
    main()
