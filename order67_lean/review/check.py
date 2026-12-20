"""Rebuild the Init-only review chain and audit its public declarations."""
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
LEAN = os.environ.get("LEAN", "lean")
PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
TARGET = "order67_lean.review.Consumer"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = {
    "order67_lean.review.Order67Review": ["Review." + n for n in
        ("omittedGain", "span32", "data", "original27", "inputs", "assemble", "small32")],
    TARGET: ["Review.assemble", "Review.small32"],
}


def audit(log, expected):
    reports = re.findall(
        r"^'Erdos151\.Order67\.([^']+)' (?:does not depend on any axioms|"
        r"depends on axioms:\s*\[([^\]]*)\])$", log, re.M)
    if [name for name, _ in reports] != expected:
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
    with TemporaryDirectory(prefix="review67-") as tmp:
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
            if module.split(".")[1] in ("failure65", "histogram27"):
                cmd.append("-DElab.async=false")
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
            if module in EXPECTED:
                audit(run.stdout, EXPECTED[module])
            done.add(module)

        build(TARGET)
        print(f"Checked {len(done)} modules and {sum(map(len, EXPECTED.values()))} axiom reports")


if __name__ == "__main__":
    main()
