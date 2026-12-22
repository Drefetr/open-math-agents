"""Serial Init-only check, adapted from order67_lean/integration/check.py."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic

ROOT = Path(__file__).resolve().parents[2]
LEAN = os.environ.get("LEAN", "lean")
PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
PREFIX = "order67_lean.highcompletion."
TARGET = PREFIX + "Consumer"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
# 35 imported modules at 6be97b7fe59748a78929ef85a2ca8cd6c7f404a1.
INPUTS = "e8bb4cf331ec259519d0667e2ced4e8d2b66b80fe7ba9bf662dfd4a31f875091"


def chain():
    """Dependency-first order. All project imports in this chain are single-line."""
    paths = {}

    def visit(module):
        if module == "Init" or module in paths:
            return
        if not module.startswith("order67_lean."):
            raise SystemExit("Unexpected dependency " + module)
        src = Path(module.replace(".", "/") + ".lean")
        for dep in re.findall(r"^import\s+([\w.]+)", (ROOT / src).read_text(encoding="utf8"), re.M):
            visit(dep)
        paths[module] = src

    visit(TARGET)
    return paths


def digest(paths):
    """SHA-256 over sorted path, NUL, binary SHA-256 of the file, for each source."""
    acc = hashlib.sha256()
    for src in sorted(paths, key=Path.as_posix):
        acc.update(src.as_posix().encode() + b"\0")
        acc.update(hashlib.sha256((ROOT / src).read_bytes()).digest())
    return acc.hexdigest()


def audit(log, consumer):
    expected = re.findall(r"^#print axioms ([\w.]+)$", consumer, re.M)
    reports = re.findall(
        r"^'Erdos151\.Order67\.HighCompletion\.([^']+)' (?:does not depend on any axioms|"
        r"depends on axioms:\s*\[([^\]]*)\])$", log, re.M)
    if len(set(expected)) != 37 or [name for name, _ in reports] != expected:
        raise SystemExit("Missing or unexpected axiom reports")
    for name, names in reports:
        extra = {s.strip() for s in names.split(",") if s.strip()} - ALLOWED
        if extra:
            raise SystemExit(f"{name} has unexpected axioms {extra}")
    return len(reports)


def main():
    start = monotonic()
    version = subprocess.check_output([LEAN, "--version"], text=True)
    if PIN not in version or "version 4.33.1," not in version:
        raise SystemExit("Expected Lean 4.33.1 at " + PIN)
    print(version.strip())
    paths = chain()
    inputs = digest(p for m, p in paths.items() if not m.startswith(PREFIX))
    print("Dependency SHA-256", inputs)
    if inputs != INPUTS:
        raise SystemExit("Dependency mismatch. Review changes before updating the pin.")
    print("Full source SHA-256", digest(paths.values()))
    with TemporaryDirectory(prefix="highcompletion67-") as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        for module, src in paths.items():
            cmd = [LEAN, "-j1", "-s65536", "-DwarningAsError=true", "--root=" + str(ROOT)]
            if module != TARGET:
                obj = Path(tmp) / src.with_suffix(".olean")
                obj.parent.mkdir(parents=True, exist_ok=True)
                cmd += ["-o", str(obj)]
            print(src, flush=True)
            run = subprocess.run([*cmd, str(src)], cwd=ROOT, env=env, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(run.stdout, end="")
            run.check_returncode()
            if module == TARGET:
                n = audit(run.stdout, (ROOT / src).read_text(encoding="utf8"))
    print(f"Checked {len(paths)} modules and {n} axiom reports in {monotonic() - start:.2f}s")


if __name__ == "__main__":
    main()
