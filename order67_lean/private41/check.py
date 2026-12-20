"""Check the Init-only private group proof and audit transitive axioms."""
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic

ROOT = Path(__file__).resolve().parents[2]
LEAN = os.environ.get("LEAN", "lean")
PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
TARGET = "order67_lean.private41.Consumer"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = ["Private41." + n for n in (
    "chooseMaximum", "Pick.allowance", "Pick.family", "slot_estimates", "pack",
    "Family.doubleMatching", "doubles", "tenDoubles", "Packing.twelveTwo",
    "baseLimits", "w5", "charge", "charges", "eleven", "dense12", "noMask12",
    "thirteen", "nine12", "excludeTen8", "excludeThree7", "TwoQuad.excludeTwo7",
    "Seventeen.Base.extract", "Seventeen.Base.sharp", "Mask17.noMask17",
    "extractShape", "shapeLimit", "minimisePairs", "Candidate.essential",
    "OneQuad.excludes", "Cheap.costThree", "Cheap.excludes", "FourQuads.excludes", "SixQuads.excludes", "Packing.table",
    "Packing.toRow", "upperRow", "upperCaps", "degree12", "privateGroups",
    "exterior40", "allCaps30", "edge123", "edge124", "edge123_of_noFive",
    "FiveQuads.clash", "fiveQuads", "noFive", "edge123_direct",
    "FourQuads.Matching.separate", "FourQuads.refined", "populationBound", "boundary123",
    "Labelled.noDuplicates", "Labelled.census", "Labelled.coverage",
    "Labelled.extract", "Labelled.bound26"
)]


def audit(log):
    reports = re.findall(
        r"^'Erdos151\.Order67\.([^']+)' (?:does not depend on any axioms|"
        r"depends on axioms:\s*\[([^\]]*)\])$", log, re.M)
    if [name for name, _ in reports] != EXPECTED:
        raise SystemExit("Missing or unexpected axiom reports")
    for name, names in reports:
        extra = {s.strip() for s in names.split(",") if s.strip()} - ALLOWED
        if extra:
            raise SystemExit(f"{name} has unexpected axioms {extra}")


def main():
    start = monotonic()
    version = subprocess.check_output([LEAN, "--version"], text=True)
    if PIN not in version or "version 4.33.1," not in version:
        raise SystemExit("Expected Lean 4.33.1 at " + PIN)
    print(version.strip())
    with TemporaryDirectory(prefix="private41-") as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        done = set()

        def build(module):
            if module == "Init" or module in done:
                return
            if not module.startswith("order67_lean."):
                raise SystemExit("Unexpected dependency " + module)
            src = Path(module.replace(".", "/") + ".lean")
            for dep in re.findall(r"^import\s+([\w.]+)", (ROOT / src).read_text(encoding="utf8"), re.M):
                build(dep)
            cmd = [LEAN, "-j1", "-s65536", "-DwarningAsError=true", "--root=" + str(ROOT)]
            if module != TARGET:
                obj = Path(tmp) / src.with_suffix(".olean")
                obj.parent.mkdir(parents=True, exist_ok=True)
                cmd += ["-o", str(obj)]
            t = monotonic()
            run = subprocess.run([*cmd, str(src)], cwd=ROOT, env=env, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(src, f"{monotonic()-t:.3f}s", flush=True)
            if run.stdout:
                print(run.stdout, end="")
            run.check_returncode()
            if module == TARGET:
                audit(run.stdout)
            done.add(module)

        build(TARGET)
        missing = {p.stem for p in (ROOT / "order67_lean/private41").glob("*.lean")
                   if "order67_lean.private41." + p.stem not in done}
        if missing:
            raise SystemExit(f"Unchecked files {sorted(missing)}")
        print(f"Elapsed {monotonic()-start:.3f}s")
        print(f"Checked {len(done)} modules and {len(EXPECTED)} axiom reports")


if __name__ == "__main__":
    main()
