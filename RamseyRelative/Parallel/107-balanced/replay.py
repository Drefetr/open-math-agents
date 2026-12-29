"""Rebuild and kernel-check the balanced theorem using pinned, isolated inputs."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
BASE = "87c8681278f2e15bf684953322c1deff75651eba"
PINS = {
    "11-lean": "ec9b64e9a31d416ab6b52807d5f125047a6f5e44",
    "23-lean": "d088ac2f4782c3dd9467429fe48c237daf92fa74",
    "47-lean": "60548606f9a36fb06b48ee57ce06d75a68ba2df0",
    "59-gap": "1ad943d7bbf570823dad75738c089bb58ca2e0e5",
}
GAP = "Maximum Transport Counting Low Seed Expose Gap Threshold Block Critical Prepare Matching MergeRows".split()
PRIOR = "Candidates Capacity FiniteCount SevenSites Obstruction Rank Assembly Four".split() + GAP
NEW = "Table107 Refill107 Rows107 Balanced107".split()
EXPECTED = ["output_good", "doubled", "balanced_gain", "no_residual"]


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def replay(work, staged):
    def extract(commit, path, external=False):
        if staged and external:
            data = (staged / path).read_bytes()
        else:
            data = sp.check_output(["git", "show", f"{commit}:{path}"], cwd=REPO)
        (work / Path(path).name).write_bytes(data)

    for path in ["DegreeThree/Candidates.lean", "Components/Capacity.lean",
                 "Parallel/48-synthesis/Four.lean"]:
        extract(BASE, "RamseyRelative/" + path)
    for folder, names in [
        ("11-lean", ["Capacity.patch", "FiniteCount.lean", "SevenSites.lean", "Obstruction.lean"]),
        ("23-lean", ["Rank.lean"]), ("47-lean", ["Assembly.lean"]),
        ("59-gap", [name + ".lean" for name in GAP]),
    ]:
        for file in names:
            extract(PINS[folder], f"RamseyRelative/Parallel/{folder}/{file}", True)

    def run(*cmd, **opts):
        return sp.run(cmd, cwd=work, check=True, **opts)

    run("sha256sum", "--check", "--strict", "--quiet", HERE / "Inputs.sha256")
    run("patch", "--batch", "--fuzz=0", "Capacity.lean", "-i", "Capacity.patch")
    for name in NEW:
        shutil.copyfile(HERE / (name + ".lean"), work / (name + ".lean"))
    os.environ.update(LEAN_PATH=str(work), LEAN_NUM_THREADS="2", LC_ALL="C")
    version = run("lean", "--version", stdout=sp.PIPE, text=True).stdout.strip()
    print(version, flush=True)
    require("version 4.33.1," in version and
            "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version, "Unexpected Lean version")
    prefix = run("lean", "--print-prefix", stdout=sp.PIPE, text=True).stdout.strip()
    checker = Path(prefix) / "bin/leanchecker"
    for name in PRIOR + NEW:
        path = work / (name + ".lean")
        require(not re.search(r"\b(sorry|admit|axiom|native_decide|sorryAx)\b", path.read_text()),
                f"Check proof source {name}")
        result = sp.run(["lean", "-j2", "-DwarningAsError=true", "-o", name + ".olean", path.name],
                        cwd=work, stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
        require(result.returncode == 0, name + "\n" + result.stdout)
        print("PASS", name, flush=True)
        if name == "Balanced107":
            print(result.stdout, end="", flush=True)
            reports = re.findall(r"^'Erdos151\.RamseyRelative\.Gap\.Round107\.(\w+)' "
                                 r"depends on axioms: \[([^]]+)\]$", result.stdout, re.M)
            require([n for n, _ in reports] == EXPECTED, "Missing theorem report")
            for n, axioms in reports:
                require(set(axioms.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}, n)
    run(checker, "-v", "--fresh", "Balanced107")
    print("PASS fresh kernel replay")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--staged", type=Path, help="root containing RamseyRelative/Parallel for pins 11,23,47,59")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        replay(Path(tmp), args.staged)
