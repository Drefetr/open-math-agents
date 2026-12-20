"""Serial Init-only checker for the Round 13 survival proof."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter

ROOT = Path(__file__).resolve().parents[2]
LEAN = os.environ.get("LEAN", "lean")
PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
DIGEST = "8caf2c65195475ba782d6afbaa64dfdb67e643353b23e05dc33531d68ab33590"
PRICES = Path("order67_lean/r13prices")
INTERFACE = PRICES / "R13Interface.lean"
PREFIX = "order67_lean.r13survival."
OK = {"propext", "Classical.choice", "Quot.sound"}


def audit(source, log):
    want = re.findall(r"^#print axioms ([\w.]+)$", source, re.M)
    reports = re.findall(
        r"^'Erdos151\.Order67\.R13\.([^']+)' (?:does not depend on any axioms|"
        r"depends on axioms:\s*\[([^\]]*)\])$", log, re.M)
    if not want or [name for name, _ in reports] != want:
        raise SystemExit("Missing or unexpected axiom reports")
    for name, names in reports:
        extra = {x.strip() for x in names.split(",") if x.strip()} - OK
        if extra:
            raise SystemExit(f"{name} has unexpected axioms {extra}")
    return len(want)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--interface", type=Path, help="fallback locked .lean file or assignment .md")
    parser.add_argument("--data", action="store_true", help="also compile WithData.lean")
    parser.add_argument("--prices", type=Path, help="fallback directory containing the Lean 15 sources")
    args = parser.parse_args()
    clock = perf_counter()
    version = subprocess.check_output([LEAN, "--version"], text=True)
    if PIN not in version or "version 4.33.1," not in version:
        raise SystemExit("Expected Lean 4.33.1 at " + PIN)
    print(version.strip())
    with TemporaryDirectory(prefix="r13survival-") as tmp:
        temp = Path(tmp).resolve()
        env = dict(os.environ, LEAN_PATH=str(temp))
        private = temp / "source"
        (private / PRICES).mkdir(parents=True)
        live = ROOT / INTERFACE
        if live.exists():
            locked = live.read_bytes()
            print("Using repository interface")
        else:
            fallback = args.interface
            if not fallback and args.prices:
                fallback = args.prices / INTERFACE.name
            if not fallback:
                raise SystemExit("Missing interface. Supply --interface PATH")
            locked = fallback.read_bytes()
            if fallback.suffix == ".md":
                locked = locked.split(b"```", 2)[1].strip() + b"\n"
            (private / INTERFACE).write_bytes(locked)
            print("Using private interface")
        if hashlib.sha256(locked).hexdigest() != DIGEST:
            raise SystemExit("R13Interface digest mismatch")
        print("R13Interface", DIGEST)
        done = set()
        targets = [PREFIX + "Probe", PREFIX + "Consumer"]
        if args.data:
            targets.append(PREFIX + "WithData")
        reports = 0

        def build(m):
            nonlocal reports
            if m == "Init" or m in done:
                return
            if not m.startswith("order67_lean."):
                raise SystemExit("Unexpected import " + m)
            src = Path(m.replace(".", "/") + ".lean")
            base = ROOT
            if not (ROOT / src).exists() and src.parent == PRICES:
                base = private
                if src != INTERFACE and args.prices:
                    (private / src).write_bytes((args.prices / src.name).read_bytes())
            source = (base / src).read_text(encoding="utf8")
            for dep in re.findall(r"^import\s+([\w.]+)", source, re.M):
                build(dep)
            cmd = [LEAN, "-j1", "-s65536", "-DwarningAsError=true", "--root=" + str(base)]
            if m not in targets:
                obj = temp / src.with_suffix(".olean")
                obj.parent.mkdir(parents=True, exist_ok=True)
                cmd += ["-o", str(obj)]
            print(src, flush=True)
            res = subprocess.run([*cmd, str(src)], env=env, cwd=base, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if res.stdout:
                print(res.stdout, end="")
            res.check_returncode()
            if m in targets:
                reports += audit(source, res.stdout)
            done.add(m)

        for target in targets:
            build(target)
        print(f"Checked {len(done)} modules, {reports} axiom reports in {perf_counter()-clock:.3f} s")


if __name__ == "__main__":
    main()
