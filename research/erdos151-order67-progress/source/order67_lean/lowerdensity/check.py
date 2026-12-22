"""Rebuild just the Init dependency closure and audit every printed axiom set."""
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic, sleep

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LEAN = os.environ.get("LEAN", "lean")
PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
TARGET = "order67_lean.lowerdensity.Consumer"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
A30 = ROOT / "order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30"
GENERATORS = ["SmallExtract.py", "PriceExtract.py", "residual.py"]
GENERATED = ["SmallData.lean", "PriceData.lean", "ResidualData.lean",
             *(f"PriceRows{i}.lean" for i in range(4))]


def closure():
    files = {}

    def visit(module):
        if module == "Init" or module in files:
            return
        if not module.startswith("order67_lean."):
            raise SystemExit("Unexpected dependency " + module)
        src = ROOT / (module.replace(".", "/") + ".lean")
        for dep in re.findall(r"^import\s+([\w.]+)", src.read_text(encoding="utf8"), re.M):
            visit(dep)
        files[module] = src

    visit(TARGET)
    if set(HERE.glob("*.lean")) - set(files.values()):
        raise SystemExit("Unreachable local module")
    return files


def hashes(files):
    paths = {s for s in files.values() if s.parent != HERE}
    paths.update(HERE / f for f in GENERATORS + GENERATED)
    paths.update(A30 / f for f in ("TenPrice.py", "TenLinks.cpp", "MaxLink.cpp"))

    def digest(p):
        return sha256(p.read_bytes().replace(b"\r\n", b"\n")).hexdigest()

    return "".join(f"{digest(p)}  {p.relative_to(ROOT).as_posix()}\n" for p in sorted(paths))


def audit(src, log):
    reports = re.findall(
        r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])$",
        log, re.M)
    prints = re.findall(r"^#print axioms (\S+)", src.read_text(encoding="utf8"), re.M)
    if len(reports) != len(prints):
        raise SystemExit("Missing axiom report in " + src.name)
    for name, values in reports:
        extra = {v.strip() for v in values.split(",") if v.strip()} - ALLOWED
        if extra:
            raise SystemExit(f"{name} has unexpected axioms {extra}")
    if src == HERE / "Consumer.lean":
        if len(prints) != 50 or [n for n, _ in reports] != [
                "Erdos151.Order67.LowerDensity." + n for n in prints]:
            raise SystemExit("Unexpected consumer reports")
        print(log, end="")
    return len(reports)


def main():
    if not __debug__ or sys.version_info < (3, 10):
        raise SystemExit("Use Python 3.10+ with assertions")
    start = monotonic()
    version = subprocess.check_output([LEAN, "--version"], text=True)
    if PIN not in version or "version 4.33.1," not in version:
        raise SystemExit("Expected Lean 4.33.1 at " + PIN)
    print(version.strip(), flush=True)
    files = closure()
    pins = hashes(files)
    if pins != (HERE / "inputs.sha256").read_text(encoding="utf8"):
        raise SystemExit("Changed inputs or missing dependency pin")
    print("Verified", len(pins.splitlines()), "SHA-256 hashes", flush=True)
    for script in GENERATORS:
        subprocess.run([sys.executable, "-B", str(HERE / script)], cwd=ROOT, check=True)
    # Reproduce the published counts too. None of the logs enter Lean.
    subprocess.run([sys.executable, "-B", str(A30 / "TenPrice.py")], cwd=A30, check=True)
    print(f"Regeneration and numerical replay {monotonic()-start:.2f}s", flush=True)
    begin = monotonic()
    with TemporaryDirectory(prefix="lowerdensity-") as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        count = 0
        for module, src in files.items():
            t = monotonic()
            obj = Path(tmp) / src.relative_to(ROOT).with_suffix(".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            cmd = [LEAN, "-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true", "--root=" + str(ROOT),
                   "-o", str(obj), str(src.relative_to(ROOT))]
            for attempt in range(7):
                run = subprocess.run(cmd, cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE,
                                     stderr=subprocess.STDOUT)
                if run.returncode != -9 or attempt == 6:
                    break
                print(f"SIGKILL during {module}, retrying", flush=True)
                sleep(5)
            print(f"{monotonic()-t:7.2f}s  {module}", flush=True)
            if run.returncode:
                print(run.stdout)
                run.check_returncode()
            count += audit(src, run.stdout)
    print(f"Checked {len(files)} modules and {count} reports in {monotonic()-begin:.2f}s")
    print(f"Total {monotonic()-start:.2f}s")


if __name__ == "__main__":
    main()
