"""Focused serial Lean 4.33.1 rebuild, warnings fatal, with transitive axiom audit."""
import argparse
from contextlib import nullcontext
import hashlib
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LEAN = os.environ.get("LEAN", "lean")
PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
INTERFACE = "8caf2c65195475ba782d6afbaa64dfdb67e643353b23e05dc33531d68ab33590"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = """priceRows_length priceKeys_nodup quote_spec rates_of_mem rates_of_absent
rates_positive token_roundtrip unpack_token code_roundtrip unpack_code token_digits
sum_words Deck.mem_expand Deck.get_token mem_filteredRows book_of_mem filteredRows_length
row_spec prices_checked inputs_of_survival first8_mem mutation_rejected""".split()
PREFIX = "order67_lean.r13prices."


def audit(log, expected):
    reports = re.findall(
        r"^'Erdos151\.Order67\.R13\.([^']+)' (?:does not depend on any axioms|"
        r"depends on axioms:\s*\[([^\]]*)\])$", log, re.M)
    if [name for name, _ in reports] != expected:
        raise SystemExit("Missing or unexpected axiom reports")
    for name, names in reports:
        extra = {s.strip() for s in names.split(",") if s.strip()} - ALLOWED
        if extra:
            raise SystemExit(f"{name} has unexpected axioms {extra}")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--target", choices=("interface", "data", "full"), default="full")
    ap.add_argument("--output", type=Path, help="empty private output root to retain")
    args = ap.parse_args()
    version = subprocess.check_output([LEAN, "--version"], text=True)
    if PIN not in version or "version 4.33.1," not in version:
        raise SystemExit("Expected Lean 4.33.1 at " + PIN)
    print(version.strip(), flush=True)
    if hashlib.sha256((HERE / "R13Interface.lean").read_bytes()).hexdigest() != INTERFACE:
        raise SystemExit("Interface digest mismatch")
    start = time.monotonic()
    if args.output:
        dest = args.output.resolve()
        if dest.is_relative_to(ROOT) or (dest.exists() and any(dest.iterdir())):
            raise SystemExit("Choose an empty private directory outside the checkout")
        dest.mkdir(exist_ok=True, parents=True)
    reports = {"Probe": ["joinInputs"], "Consumer": EXPECTED}
    with (nullcontext(dest) if args.output else TemporaryDirectory(prefix="price67-")) as tmp:
        env = dict(os.environ, LEAN_PATH=str(tmp))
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
            obj = Path(tmp) / src.with_suffix(".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            t = time.monotonic()
            run = subprocess.run([*cmd, "-o", str(obj), str(src)], cwd=ROOT, env=env,
                                 text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(f"{src} {time.monotonic()-t:.3f}s", flush=True)
            if run.stdout:
                print(run.stdout, end="")
            run.check_returncode()
            if module.startswith(PREFIX) and src.stem in reports:
                audit(run.stdout, reports[src.stem])
            done.add(module)

        build(PREFIX + "Probe")
        if args.target != "interface":
            build(PREFIX + "Membership")
        if args.target == "full":
            build(PREFIX + "Consumer")
        print(f"Checked {len(done)} modules in {time.monotonic()-start:.1f}s")
        try:
            import resource
            print("Peak child RSS (KiB on Linux)", resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
        except ImportError:
            pass


if __name__ == "__main__":
    main()
