"""Check only the adapters and their small source closure with precompiled Mathlib."""
import argparse
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PACKAGE = HERE.relative_to(ROOT)
REDUCTION = PACKAGE.parent / "reduction"
PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
PREFIX = "Erdos151.Order67.Adapters."
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
LEAN = os.environ.get("LEAN", "lean")
BASE = "Basic Degrees Signing TwoTriangles Deletion Completion Finite Stages Host Invariants Presentation NormalForm"
SOURCES = [REDUCTION / (m + ".lean") for m in BASE.split()] + [
    PACKAGE / "Basic.lean", Path("Order67BareEdges.lean"), PACKAGE / "Graph.lean",
    Path("RootedSpokeExtension.lean"), Path("ResidualComparison.lean"),
    PACKAGE / "Host.lean",
]
INPUTS = {
    "Order67Reduction": ("1d1f556b1a072f7d69104185fe3d0f1b31a71a3f67b3de6445e961022e5fddc7",
                         ("highCount", "Safe")),
    "Order67LinkTrimming": ("d3dcf2b83dfb398c7a0a8f82fac2aa8a4dabb8df7e6209e420c5528c7ccb1295",
                            ("triangleHasColor",)),
    "Order67NormalForm": ("94fb9e4c568d09bac90eecf299036a7d51dcec1ee37ce98ecbdef6ad2dde3c9d",
                          ("DiameterTwo",)),
}


def formula_source():
    lines = ["namespace Erdos151.Order67.Adapters.SourceCheck", "open Finset SimpleGraph"]
    for module, (digest, names) in INPUTS.items():
        text = (ROOT / (module + ".lean")).read_text(encoding="utf-8")
        if sha256(text.encode()).hexdigest() != digest:
            raise SystemExit(f"Review changed definition source {module}")
        if module == "Order67LinkTrimming":
            lines += ["open scoped Classical", "variable {n : ℕ}"]
        for name in names:
            found = re.findall(rf"^(?:noncomputable )?def {name} .+?(?=\n\n)", text, re.M | re.S)
            if len(found) != 1:
                raise SystemExit(f"Missing or ambiguous definition {name}")
            lines.append(found[0])
    return "\n\n".join(lines + ["end Erdos151.Order67.Adapters.SourceCheck", ""])


def preflight(project):
    version = subprocess.check_output([LEAN, "--version"], text=True)
    if "version 4.33.1," not in version or PIN not in version:
        raise SystemExit("Expected Lean 4.33.1 at " + PIN)
    print(version.strip(), flush=True)
    manifest = json.loads((HERE.parent / "build/dependency_manifest.json").read_text(encoding="utf-8"))
    formal = manifest["formal_conjectures"]
    if (manifest["toolchain"]["lean_commit"], formal["revision"], formal["packages"]["mathlib"]) != (
            PIN, FORMAL, MATHLIB):
        raise SystemExit("Recorded build pins changed")
    paths = [Path(p).resolve() for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    if not paths:
        raise SystemExit("Set LEAN_PATH to the pinned Mathlib and dependency library directories")
    required = {"Order67NormalForm"} if project else set()
    built = set()
    for file in SOURCES + [PACKAGE / "Consumer.lean"]:
        text = (ROOT / file).read_text(encoding="utf-8")
        for mod in re.findall(r"^import (\S+)$", text, re.M):
            if mod == "Init" or mod in built:
                continue
            if not mod.startswith("Mathlib."):
                raise SystemExit(f"Unexpected dependency {mod} of {file}")
            required.add(mod)
        built.add(".".join(file.with_suffix("").parts))
    for mod in sorted(required):
        hits = [p / (mod.replace(".", "/") + ".olean") for p in paths]
        hits = [h for h in hits if h.is_file()]
        if len(hits) != 1:
            raise SystemExit(f"Require exactly one prebuilt {mod}, found {hits}")
        print(mod, hits[0], flush=True)
    return paths


def reports(source, log):
    expected = [PREFIX + n for n in re.findall(r"^#print axioms (\S+)$", source, re.M)]
    actual = re.findall(
        r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])$", log, re.M)
    if [n for n, _ in actual] != expected or PREFIX + "reduce67" not in expected:
        raise SystemExit("Missing or unexpected axiom reports")
    groups = Counter()
    for name, line in actual:
        axioms = {a.strip() for a in line.split(",") if a.strip()}
        if not axioms <= ALLOWED:
            raise SystemExit(f"{name} uses {axioms - ALLOWED}")
        groups[tuple(sorted(axioms))] += 1
    print(f"Checked {len(expected)} reports {dict(groups)}", flush=True)


def run(src, out, env, diagnostic=False):
    root = out if diagnostic else ROOT
    cmd = [LEAN, "-j1", "-s65536", "--root=" + str(root)]
    if diagnostic or src.parent == PACKAGE or src.parent == REDUCTION:
        cmd.append("-DwarningAsError=true")
    if not diagnostic:
        obj = out / src.with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        cmd.extend(["-o", str(obj)])
    start = perf_counter()
    proc = subprocess.run(cmd + [str(src)], env=env, cwd=root, encoding="utf-8",
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(f"{src} {perf_counter()-start:.3f} s", flush=True)
    if proc.stdout:
        print(proc.stdout, end="", flush=True)
    if proc.returncode:
        sys.exit(proc.returncode)
    return proc.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", action="store_true",
                        help="import a prebuilt Order67NormalForm instead of probing four formulas")
    project = parser.parse_args().project
    start = perf_counter()
    paths = preflight(project)
    mode = "import Order67NormalForm\n" if project else formula_source()
    print("Live project objects" if project else "Isolated source formulas only", flush=True)
    with TemporaryDirectory(prefix="adapters67-") as tmp:
        out = Path(tmp).resolve()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [out, *paths])))
        for src in SOURCES:
            run(src, out, env)
        consumer = (HERE / "Consumer.lean").read_text(encoding="utf-8")
        header, body = consumer.split("\n", 1)
        source = header + "\n" + mode + "\n" + body + "\n" + (
            HERE / "Project.lean.in").read_text(encoding="utf-8")
        diag = Path("Diagnostics.lean")
        (out / diag).write_text(source, encoding="utf-8")
        reports(source, run(diag, out, env, True))
    print(f"Total {perf_counter()-start:.3f} s")


if __name__ == "__main__":
    main()
