"""Serial Init-only build, data consistency and public axiom audit for H32."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DATA = ROOT / "order67_lower33"
LEAN = os.environ.get("LEAN", "lean")
PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
TARGET = "order67_lean.selection32.Consumer"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def audit(log, source):
    expected = re.findall(r"^#print axioms ([\w.]+)$", source, re.M)
    reports = re.findall(
        r"^'Erdos151\.Order67\.Selection32\.([^']+)' (?:does not depend on any axioms|"
        r"depends on axioms:\s*\[([^\]]*)\])$", log, re.M)
    if not expected or [name for name, _ in reports] != expected:
        raise SystemExit("Missing or unexpected axiom reports")
    for name, names in reports:
        extra = {s.strip() for s in names.split(",") if s.strip()} - ALLOWED
        if extra:
            raise SystemExit(f"{name} has unexpected axioms {extra}")
    print(f"Audited {len(reports)} exports")


def dependencies():
    done = {}

    def visit(module):
        if module == "Init" or module in done:
            return
        if not module.startswith("order67_lean."):
            raise SystemExit("Unexpected dependency " + module)
        src = ROOT / (module.replace(".", "/") + ".lean")
        text = src.read_text(encoding="utf8")
        if src.parent == HERE and re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", text):
            raise SystemExit(f"Unexpected token in {src}")
        for dep in re.findall(r"^import\s+([\w.]+)", text, re.M):
            visit(dep)
        done[module] = src

    visit(TARGET)
    return done


def pins(sources):
    paths = {p for p in sources if p.parent != HERE}
    paths.add(DATA / "SHA256SUMS")
    return "".join(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(ROOT).as_posix()}\n"
                   for p in sorted(paths))


def replay():
    start = time.monotonic()
    subprocess.run(["sha256sum", "--check", "--quiet", "SHA256SUMS"], cwd=DATA, check=True)
    log = subprocess.check_output([sys.executable, "-B", "Check33.py", "--small"],
                                  cwd=DATA, text=True)
    def lines(output):
        return [s for s in output.splitlines() if re.match(r"^(?:\d\d |e=\d+ certificates=|Covered 36 )", s)]
    rows = lines(log)
    if len(rows) != 55 or rows != lines((DATA / "Replay.txt").read_text(encoding="utf8")):
        raise SystemExit("Historical price replay mismatch")
    print(f"Matched 50 historical certificates and five summaries in {time.monotonic()-start:.2f}s")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--replay", action="store_true", help="also rerun Check33.py --small")
    args = parser.parse_args()
    version = subprocess.check_output([LEAN, "--version"], text=True)
    if PIN not in version or "version 4.33.1," not in version:
        raise SystemExit("Expected Lean 4.33.1 at " + PIN)
    print(version.strip(), flush=True)
    modules = dependencies()
    extra = set(HERE.rglob("*.lean")) - set(modules.values())
    if extra:
        raise SystemExit(f"Unimported files: {extra}")
    if pins(modules.values()) != (HERE / "Inputs.sha256").read_text(encoding="utf8"):
        raise SystemExit("Input drift. Review external imports or historical data.")
    subprocess.run([sys.executable, "-B", str(HERE / "cases.py")], check=True)
    start = time.monotonic()
    with TemporaryDirectory(prefix="selection32-") as tmp:
        env = dict(os.environ, LEAN_PATH=tmp, MIMALLOC_PURGE_DELAY='0')
        for module, src in modules.items():
            rel = src.relative_to(ROOT)
            cmd = [LEAN, "-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true", "--root=" + str(ROOT)]
            if module != TARGET:
                obj = Path(tmp) / rel.with_suffix(".olean")
                obj.parent.mkdir(parents=True, exist_ok=True)
                cmd += ["-o", str(obj)]
            print(rel, flush=True)
            for attempt in range(3):
                run = subprocess.run([*cmd, str(rel)], cwd=ROOT, env=env, text=True,
                                     stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                if run.returncode != -9 or attempt == 2:
                    break
                print("SIGKILL, retrying the same module", flush=True)
                time.sleep(2)
            if run.stdout:
                print(run.stdout, end="")
            run.check_returncode()
            if module == TARGET:
                audit(run.stdout, src.read_text(encoding="utf8"))
    print(f"Checked {len(modules)} modules in {time.monotonic()-start:.2f}s", flush=True)
    if args.replay:
        replay()


if __name__ == "__main__":
    main()
