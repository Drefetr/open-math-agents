"""Focused Lean 4.33.1 driver. Run in an isolated checkout with Python assertions."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OWN = HERE.relative_to(ROOT)
TARGET = "order67_lean.lowerprices.Consumer"
LEAN = os.environ.get("LEAN", "lean")
PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
SHARED = "e6f2fb9ba526dbbda4df021434da349e7b3b2a03351ed9d49dad4a59c6cbde79"
GENERATED = "2986dfd1e5c81202192e3fb20ba24816740ada25b898b16fb733e53283a0a606"


def digest(items):
    h = hashlib.sha256()
    for p, f in sorted(items):
        h.update(p.as_posix().encode() + b"\0" + hashlib.sha256(f.read_bytes()).digest())
    return h.hexdigest()


def graph(generated):
    files = {}
    def visit(module):
        if module == "Init" or module in files:
            return
        if not module.startswith("order67_lean."):
            raise ValueError(module)
        p = Path(module.replace(".", "/") + ".lean")
        f = ROOT/p if (ROOT/p).exists() else generated/p
        text = f.read_text(encoding="utf8")
        if p.parent == OWN and re.search(r"\b(sorry|admit|axiom|native_decide)\b", text):
            raise ValueError(p)
        for dep in re.findall(r"^import\s+([\w.]+)", text, re.M):
            visit(dep)
        files[module] = (p, f)
    visit(TARGET)
    return list(files.values())


def audit(log):
    reports = re.findall(
        r"^'Erdos151\.Order67\.LowerPrices\.([^']+)' (?:does not depend on any axioms|"
        r"depends on axioms:\s*\[([^\]]*)\])$", log, re.M)
    expected = re.findall(r"^#print axioms ([\w.]+)$", (HERE/"Consumer.lean").read_text(), re.M)
    assert {"price_bound", "original26", "exclude26_e8", "exclude_original26",
            "Selection.exclude32", "live_of_paid"} <= set(expected)
    assert [n for n, _ in reports] == expected
    for name, names in reports:
        assert {s.strip() for s in names.split(",") if s.strip()} <= ALLOWED, (name, names)
    return len(reports)


def run(work, args):
    src = work/"generated"
    (src/OWN).mkdir(parents=True)
    for script, a in (("Inventory.py", []), ("Extract.py", [src/OWN])):
        subprocess.run([sys.executable, "-B", HERE/script, *a], cwd=ROOT, check=True)
    files = graph(src)
    shared = [(p,f) for p,f in files if p.parent != OWN]
    gen = [(p,f) for p,f in files if f.is_relative_to(src)]
    print(f"{len(files)} modules, {len(shared)} shared {digest(shared)}, "
          f"{len(gen)} generated {digest(gen)}", flush=True)
    assert {f for _,f in gen} == set((src/OWN).glob("*.lean"))
    assert {f for _,f in files if f.parent == HERE} == set(HERE.glob("*.lean"))
    assert (digest(shared),digest(gen)) == (SHARED,GENERATED)
    if args.inputs_only:
        return
    version = subprocess.check_output([LEAN, "--version"], text=True)
    if PIN not in version or "version 4.33.1," not in version:
        raise SystemExit("Expected Lean 4.33.1 at " + PIN)
    print(version.strip(), flush=True)
    obj = args.consumer_only.resolve() if args.consumer_only else work/"build"
    env = dict(os.environ, LEAN_PATH=str(obj))
    for p, f in files:
        target = f == HERE/"Consumer.lean"
        out = obj/p.with_suffix(".olean")
        if args.consumer_only and not target:
            assert out.is_file(), p
            continue
        cmd = [LEAN, "-j1", "-s65536", "-DwarningAsError=true", "-DElab.async=false"]
        if not target:
            out.parent.mkdir(parents=True, exist_ok=True)
            cmd += ["-o", str(out)]
        t = time.monotonic()
        proc = subprocess.run([*cmd, str(p)], cwd=src if f.is_relative_to(src) else ROOT,
                              env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(f"{p} {time.monotonic()-t:.2f}s", flush=True)
        if proc.stdout:
            print(proc.stdout, end="")
        proc.check_returncode()
        if target:
            print("Axiom reports checked", audit(proc.stdout))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--inputs-only", action="store_true", help="hash and extract only, no Lean")
    mode.add_argument("--consumer-only", type=Path, metavar="OLEAN_ROOT",
                      help="smoke test using existing checked dependencies, no rebuild of those files")
    args = parser.parse_args()
    t = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="lowerprices-") as tmp:
        run(Path(tmp), args)
    print(f"Elapsed {time.monotonic()-t:.2f}s")
