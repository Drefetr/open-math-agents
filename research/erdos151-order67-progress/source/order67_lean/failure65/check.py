"""Rebuild the Init-only 65-edge chain and audit its public declarations."""
import os
from contextlib import nullcontext
import time
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory, mkdtemp

ROOT = Path(__file__).resolve().parents[2]
LEAN = os.environ.get("LEAN", "lean")
PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
TARGET = "order67_lean.failure65.Consumer"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CONSUMER = ROOT / "order67_lean/failure65/Consumer.lean"


def expected():
    return re.findall(r"^#print axioms (?:Erdos151\.Order67\.)?([\w.]+)", CONSUMER.read_text(), re.M)


def audit(log):
    reports = re.findall(
        r"^'Erdos151\.Order67\.([^']+)' (?:does not depend on any axioms|"
        r"depends on axioms:\s*\[([^\]]*)\])$", log, re.M)
    if [name for name, _ in reports] != expected() or "Failure.failure" not in expected():
        raise SystemExit("Missing or unexpected axiom reports")
    for name, names in reports:
        extra = {s.strip() for s in names.split(",") if s.strip()} - ALLOWED
        if extra:
            raise SystemExit(f"{name} has unexpected axioms {extra}")


def main():
    start = time.monotonic()
    version = subprocess.check_output([LEAN, "--version"], text=True)
    if PIN not in version or "version 4.33.1," not in version:
        raise SystemExit("Expected Lean 4.33.1 at " + PIN)
    print(version.strip())
    out = (nullcontext(mkdtemp(prefix="failure65-")) if os.environ.get("KEEP_FAILURE65")
           else TemporaryDirectory(prefix="failure65-"))
    with out as tmp:
        print(tmp, flush=True)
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
            cmd = [LEAN, "-j1", "-DElab.async=false", "-s65536", "-DwarningAsError=true", "--root=" + str(ROOT)]
            if module != TARGET:
                obj = Path(tmp) / src.with_suffix(".olean")
                obj.parent.mkdir(parents=True, exist_ok=True)
                cmd += ["-o", str(obj)]
            then = time.monotonic()
            run = subprocess.run([*cmd, str(src)], cwd=ROOT, env=env, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(src, f"{time.monotonic()-then:.2f}s", flush=True)
            if run.stdout:
                print(run.stdout, end="")
            run.check_returncode()
            if module == TARGET:
                audit(run.stdout)
            done.add(module)

        build("order67_lean.failure65.Cert")
        build(TARGET)
        print(f"Elapsed {time.monotonic()-start:.2f}s")
        print(f"Checked {len(done)} modules and {len(expected())} axiom reports")


if __name__ == "__main__":
    main()
