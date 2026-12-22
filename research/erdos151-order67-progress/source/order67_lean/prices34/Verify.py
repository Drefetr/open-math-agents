"""Check only H34 and three Lean 04 dependencies in a new output tree."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

import Extract

if not __debug__:
    raise SystemExit("Use Python with assertions enabled")
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PREFIX = HERE.relative_to(ROOT)
BASE = PREFIX.parent/"certificates"
PUBLIC = """
Mask.mem_expand width_round unpack_length listed_good column_floor occurrences_length
rhs_exact adjusted bound mask_size trial_keys_nodup mask_exact points_nodup point_iff
group_counts unique_group price_counts price_present in_group Step.valid Step.mem_cells
Step.checked maxima all_chains Step.at_cell step_bound chain_sound exclude_points
pilot_points pilot_values pilot_first pilot_second pilot_exclusion
enumerated_iff columns_checked column_count witness_listed total_count minimum
table_bound table_exclusion mass_bound exclude_with_tables
""".split()


def manifest(file, directory):
    entries = {}
    for line in (HERE/file).read_text().splitlines():
        digest, name = line.split()
        assert name not in entries and sha256((directory/name).read_bytes()).hexdigest() == digest, name
        entries[name] = digest
    return entries


def compiler(path):
    lean = shutil.which(path)
    if not lean:
        raise SystemExit("Pass --lean with the path to Lean 4.33.1")
    lean = str(Path(lean).absolute())
    pin = json.loads((ROOT/PREFIX.parent/"build/dependency_manifest.json").read_bytes())
    fc = pin["formal_conjectures"]
    assert fc["revision"] == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
    assert fc["packages"]["mathlib"] == "0df444a360eaa60ab8c11dca51a86af692955474"
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    print(version, flush=True)
    assert "version 4.33.1," in version and pin["toolchain"]["lean_version"] == "4.33.1"
    assert pin["toolchain"]["lean_commit"] == "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
    assert pin["toolchain"]["lean_commit"] in version
    return lean


def audit(driver, lean, out):
    lines = ["import order67_lean.prices34.Full", "open "+Extract.NS]
    for name in PUBLIC:
        lines.extend(["#check "+name, "#print axioms "+name])
    (out/"Axioms.lean").write_bytes(("\n".join(lines)+"\n").encode())
    output = driver.run(lean, Path("Axioms.lean"), out, private=True, report=True)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name in PUBLIC:
        decl = re.escape(Extract.NS+"."+name)
        result = re.search("'"+decl+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
                           output)
        assert result, name
        if result.group(1):
            assert set(re.split(r",\s*", result.group(1))) <= allowed, result.group()
    print(len(PUBLIC), "axiom reports passed,", sha256(output.encode()).hexdigest())


def verify(args, out):
    start = time.monotonic()
    print("Private output", out)
    lean = compiler(args.lean)
    manifest("checker.sha256", ROOT/BASE)
    # Reuse only the published, path-isolated Lean subprocess runner.
    spec = importlib.util.spec_from_file_location("cert_runner", ROOT/BASE/"Verify.py")
    driver = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(driver)
    Extract.check_sources()
    for script, params in [(Extract.INTERVAL/"by_high/H34/CollisionFree.py", []),
                           (HERE/"Mutations.py", []), (HERE/"Extract.py", [str(out)])]:
        subprocess.run([sys.executable, "-B", str(script), *params], cwd=ROOT, check=True)
    names = manifest("generated.sha256", out)
    modules = [f"Price{i:02}.lean" for i in range(1, 15)]
    assert set(names) == {"Trial.lean", "Data.lean", *modules,
                          *(f"Map{i:02}.json" for i in range(1, 15))}
    for name in ["Trial.lean", "Data.lean"]:
        assert (HERE/name).read_bytes() == (out/name).read_bytes(), name
    print(f"Replay, mutations and generation {time.monotonic()-start:.3f} s", flush=True)
    (out/BASE).mkdir(parents=True)
    (out/PREFIX).mkdir(parents=True)
    for module in ["Core", "Coverage", "Sparse"]:
        driver.run(lean, BASE/(module+".lean"), out)

    def build(*modules):
        for module in modules:
            driver.run(lean, PREFIX/(module+".lean"), out)

    build("Columns", "Data", "Domain", "Trial", "Bound")
    with ThreadPoolExecutor(max_workers=args.jobs) as workers:
        first = [workers.submit(driver.run, lean, Path(name), out, private=True) for name in modules[:2]]
        checks = workers.submit(build, "Partition", "Chains")
        rest = [workers.submit(driver.run, lean, Path(name), out, private=True) for name in modules[2:]]
        for job in [*first, checks]:
            job.result()
        build("Pilot")
        for job in rest:
            job.result()
    build("Full", "Negative")
    driver.run(lean, PREFIX/"Consumer.lean", out, report=True)
    audit(driver, lean, out)
    print(f"Full H34 check passed in {time.monotonic()-start:.3f} s", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--jobs", type=int, default=1, choices=range(1, 9))
    parser.add_argument("--out", type=Path, help="retain a fresh directory outside the repository")
    args = parser.parse_args()
    if args.out:
        out = args.out.resolve()
        assert not out.is_relative_to(ROOT)
        out.mkdir(parents=True, exist_ok=False)
        verify(args, out)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            verify(args, Path(tmp).resolve())
