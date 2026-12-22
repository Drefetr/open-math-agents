"""Run only the standalone certificate modules with a clean, private LEAN_PATH."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
from hashlib import sha256

if not __debug__:
    raise SystemExit("Run without -O")
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PREFIX = HERE.relative_to(ROOT)
PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
BASE = "Core Coverage Example Sparse Host Blocks Data Mixed Root H38 Negative".split()
PUBLIC = """
equality_rows check_sound refute_sound floor_bound covers_sound exclude_of_coverage
exclude_checked Example.valid Example.two Example.impossible_sound
Sparse.total_priced Sparse.upper Sparse.lower H38.rhs_nine H38.adjusted H38.bound
H38.listed_good H38.mixed_test H38.mixed_point H38.mixed_attains H38.mixed_values
H38.mixed_refute H38.mixed_infeasible H38.mixed_bound H38.Root.comparison H38.Root.coefficient
H38.Step.valid H38.all_chains
H38.chain_sound H38.exclude_points H38.live_iff H38.table_size H38.table_coverage
H38.point_for_bit H38.exclude_of_bridge
""".split()
FULL = """
H38.columns_checked H38.column_count H38.witness_listed H38.minimum H38.mixed_table_bound
H38.table_exclusion H38.exclude_with_tables
""".split()


def run(lean, path, out, private=False, report=False):
    cwd = out if private else ROOT
    name = path.stem
    command = [lean, "-j1", "-DElab.async=false"]
    if not report:
        command.extend(["-o", str(out/path.with_suffix(".olean"))])
    command.append(str(path))
    log = out/(name+".log")
    env = dict(os.environ, LEAN_PATH=str(out))
    t = time.monotonic()
    peak = "n/a"
    with log.open("wb") as f:
        proc = subprocess.Popen(command, cwd=cwd, env=env, stdout=f, stderr=subprocess.STDOUT)
        if hasattr(os, "wait4"):
            _, status, usage = os.wait4(proc.pid, 0)
            proc.returncode = os.waitstatus_to_exitcode(status)
            peak = str(usage.ru_maxrss // (1024 if sys.platform == "darwin" else 1))
        else:
            proc.wait()
    print(f"{name} {(cwd/path).stat().st_size} bytes {time.monotonic()-t:.3f} s "
          f"peak RSS {peak} KiB", flush=True)
    output = log.read_text()
    if output:
        print(output, end="")
    if proc.returncode or "warning:" in output:
        raise SystemExit(f"Check failed in {name}")
    return output


def consumer(lean, out, full):
    names = PUBLIC + (FULL if full else [])
    imports = ["Example", "Blocks", "Root", "H38"] + (["Full"] if full else [])
    lines = [f"import order67_lean.certificates.{m}" for m in imports]
    lines += ["open Erdos151.Order67.Certificates"]
    for name in names:
        lines.extend(["#check "+name, "#print axioms "+name])
    (out/"Consumer.lean").write_bytes(("\n".join(lines)+"\n").encode())
    output = run(lean, Path("Consumer.lean"), out, private=True, report=True)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name in names:
        decl = re.escape("Erdos151.Order67.Certificates."+name)
        result = re.search("'"+decl+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
                           output)
        assert result, name
        if result.group(1):
            assert set(re.split(r",\s*", result.group(1))) <= allowed, result.group()
    print(f"{len(names)} declarations passed the axiom audit")


def verify(args, out):
    lean = shutil.which(args.lean)
    if not lean:
        raise SystemExit("Pass --lean with the path to Lean 4.33.1")
    version = subprocess.check_output([lean, "--version"], text=True)
    print(version, out, flush=True)
    assert "version 4.33.1," in version and PIN in version
    (out/PREFIX).mkdir(parents=True)
    generated = []
    if args.full or args.replay:
        cmd = [sys.executable, "-B", str(HERE/"Extract.py")]
        if args.full:
            cmd += ["--full", str(out)]
        subprocess.run(cmd, check=True)
    for line in (HERE/"generated.sha256").read_text().splitlines():
        digest, name = line.split()
        if name == "Data.lean":
            path = HERE/name
        elif args.full:
            path = out/name
            if name.endswith(".lean"):
                generated.append(Path(name))
        else:
            continue
        assert sha256(path.read_bytes()).hexdigest() == digest, name
    for name in BASE:
        run(lean, PREFIX/(name+".lean"), out)
    if args.full:
        for path in generated:
            run(lean, path, out, private=True)
        run(lean, PREFIX/"Full.lean", out)
    consumer(lean, out, args.full)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--out", type=Path, help="keep diagnostics in this new external directory")
    parser.add_argument("--replay", action="store_true", help="cross-check Data.lean with Replay.host")
    parser.add_argument("--full", action="store_true", help="also generate and prove all five column tables")
    args = parser.parse_args()
    if args.out:
        out = args.out.resolve()
        assert not out.is_relative_to(ROOT)
        out.mkdir(parents=True, exist_ok=False)
        verify(args, out)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            verify(args, Path(tmp).resolve())
