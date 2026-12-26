"""Rebuild cap 20 and independently replay the integer and kernel certificates."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "lean"
GENERATED = ROOT / "generated"
BASE = ROOT.parent / "Cap19Research/AdaptiveClosure"
sys.path.insert(0, str(BASE))

CORE = """Comparison20 Host162 Peak162 Route162 Terminal162 Bid162
HostPrice20 Suffix162 TerminalPrice20 CutPrice20 GroupPrice20 Crossing162
Balance162 Gate162 Generator162 Limit20 Dual20 Profiles20 Rows162 Axes162
Threshold162 Sheet162""".split()
END = ["Endpoint162", "Minimum20"]
DIRECTIONS = [f"Dir162_{i}" for i in range(1, 82)]
SUPPORTS = [f"Support162_{s}" for s in range(20, 163)]
REPORTS = {
    "Endpoint162": {"checked162", "covered162", "no_cap20_162", "no_cap20_of_162_le",
                    "twenty_one", "safe21"},
    "Minimum20": {"minimum20"},
    "Profiles20": {"impossible160", "impossible161"},
    "All162": {"covered162"},
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(*cmd, cwd=ROOT):
    p = subprocess.run(cmd, text=True, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode:
        print(p.stdout, flush=True)
        p.check_returncode()
    return p.stdout


def inventory(directory):
    return "".join(f"{hashlib.sha256(f.read_bytes()).hexdigest()}  {f.name}\n"
                   for f in sorted(directory.iterdir()) if f.is_file())


def inputs():
    columns = sorted(f.stem for f in GENERATED.glob("Col162*.lean"))
    modules = {"Inputs162", "Values162", "Select162", "All162", *DIRECTIONS, *SUPPORTS, *columns}
    if len(columns) != 30 or modules != {f.stem for f in GENERATED.glob("*.lean")}:
        raise ValueError("Incomplete generated module list")
    if set(CORE + END) != {f.stem for f in SOURCE.glob("*.lean")}:
        raise ValueError("Handwritten source inventory differs from the build list")
    return columns


def arithmetic():
    from comparison import certificate, pure_threshold
    from cert import Z, bill
    if not __debug__:
        raise RuntimeError("Run without -O")
    tables = re.findall("0x([A-F0-9]+)", (SOURCE / "Comparison20.lean").read_text())
    assert tables == ["".join(f"{certificate(19, m)[i]:03X}" for m in reversed(range(147)))
                      for i in (0, 2, 3)]
    assert pure_threshold(19) == 147 and pure_threshold(20) == 160
    assert min(Z(20, 160, d) for d in range(21)) == 26
    assert min(Z(20, 162, d) for d in range(21)) > 0
    for d in range(21):
        for b in range(d + 1):
            closed = 40 if d == 20 else max(880 - 42*d + max(0, d-b-6),
                144-2*b if d == 18 else 221-5*b if d == 17 else 736-28*d-8*b if d <= 16 else 0)
            assert bill(20, d, b) == closed
    print(run(sys.executable, "-B", "replay.py"), end="", flush=True)
    expected = (ROOT / "Certificates.sha256").read_text()
    assert inventory(GENERATED) == expected
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp) / "generated"
        print(run("node", "generate.js", out), end="", flush=True)
        assert inventory(out) == expected
        r = json.loads((out / "replay.json").read_text())
        assert (r["count"], r["pairs"], r["scores"]) == (350064, 10296, 28355184)
        assert len(r["directions"]) == 81
        assert r["worst"] == dict(s=67, k=25, m=-15, direction=46, margin="35395")
    print("Verified both arithmetic replays, comparison tables and all generated files.", flush=True)


def audit(name, src, log):
    if re.search(r"\b(?:sorry|admit|axiom|native_decide|implemented_by)\b", src):
        raise ValueError(f"Unsupported declaration in {name}")
    reports = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log)
    if "warning:" in log or "error:" in log or len(reports) != src.count("#print axioms "):
        raise ValueError(f"Unclean log for {name}\n{log}")
    if not reports and not (name.startswith("Col162") or name in {"Values162", "Bid162", "Threshold162"}):
        raise ValueError(f"Missing axiom inspection in {name}")
    required = REPORTS.get(name)
    if required and {t.split(".")[-1] for t, _ in reports} != required:
        raise ValueError(f"Incomplete axiom inspection in {name}")
    for theorem, axioms in reports:
        if not {a.strip() for a in axioms.split(",") if a.strip()} <= ALLOWED:
            raise ValueError(f"Unexpected axioms in {theorem}: {axioms}")


def build(out, jobs, deps, cap19, columns, replay):
    if "version 4.33.1," not in run("lean", "--version"):
        raise RuntimeError("Use Lean 4.33.1")
    if cap19 is None:
        # Reconstruct the imported modules using the adjacent project's build.
        run(sys.executable, "-B", "-c",
            "from pathlib import Path; import verify,sys; "
            "verify.build(Path(sys.argv[1]), Path(sys.argv[2]), bool(int(sys.argv[3])), False, 1)",
            out, deps, str(int(replay)), cwd=BASE)
        cap19 = out
    search = [out, cap19, deps] + [Path(p).resolve() for p in os.getenv("LEAN_PATH", "").split(os.pathsep) if p]
    os.environ["LEAN_PATH"] = os.pathsep.join(map(str, search))

    def one(name):
        folder = SOURCE if name in CORE + END else GENERATED
        src = name + ".lean"
        log = run("lean", "-j1", "-s131072", "-o", out / (name + ".olean"), src, cwd=folder)
        audit(name, (folder / src).read_text(), log)
        if replay:
            check = run("leanchecker", "-v", name, cwd=SOURCE)
            if "replaying " + name not in check.splitlines():
                raise ValueError(f"Missing replay of {name}")
            log += check
        print(name, log.strip(), flush=True)

    groups = [[m] for m in CORE]
    groups += [columns + ["Values162"], ["Inputs162"], DIRECTIONS + SUPPORTS,
               ["Select162"], ["All162"], ["Endpoint162"], ["Minimum20"]]
    with ThreadPoolExecutor(jobs) as pool:
        for group in groups:
            list(pool.map(one, group))
    print(f"Passed {sum(map(len, groups))} cap-20 modules, leanchecker={replay}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--deps", type=Path, help="Lean134 project/build directory")
    parser.add_argument("--cap19", type=Path, help="reuse previously built AdaptiveClosure oleans")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--replay", action="store_true", help="also run leanchecker on every module")
    parser.add_argument("--arithmetic-only", action="store_true")
    args = parser.parse_args()
    cols = inputs()
    if not args.arithmetic_only and not args.deps:
        parser.error("supply --deps or --arithmetic-only")
    arithmetic()
    if not args.arithmetic_only:
        with tempfile.TemporaryDirectory(prefix="cap20-") as tmp:
            build(Path(tmp).resolve(), args.jobs, args.deps.resolve(),
                  args.cap19.resolve() if args.cap19 else None, cols, args.replay)
