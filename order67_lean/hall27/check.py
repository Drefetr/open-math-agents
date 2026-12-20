"""Rebuild the Init-only local Hall chain and audit its public declarations."""
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
LEAN = os.environ.get("LEAN", "lean")
PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
TARGET = "order67_lean.hall27.Consumer"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = ["LocalHall." + name for name in re.findall(
    r"^#print axioms ([\w.]+)$", Path(__file__).with_name("Consumer.lean").read_text(encoding="utf8"),
    re.M)]
if len(EXPECTED) != 43 or "LocalHall.hall27" not in EXPECTED:
    raise SystemExit("Unexpected audit list")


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
    version = subprocess.check_output([LEAN, "--version"], text=True)
    if PIN not in version or "version 4.33.1," not in version:
        raise SystemExit("Expected Lean 4.33.1 at " + PIN)
    print(version.strip())
    with TemporaryDirectory(prefix="hall27-") as tmp:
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
            run = subprocess.run([*cmd, str(src)], cwd=ROOT, env=env, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(src, flush=True)
            if run.stdout:
                print(run.stdout, end="")
            run.check_returncode()
            if module == TARGET:
                audit(run.stdout)
            done.add(module)

        build(TARGET)
        owned = {f"order67_lean.hall27.{p.stem}" for p in Path(__file__).parent.glob("*.lean")}
        if owned - done:
            raise SystemExit(f"Unchecked Hall modules {sorted(owned - done)}")
        print(f"Checked {len(done)} modules and {len(EXPECTED)} axiom reports")


if __name__ == "__main__":
    main()
