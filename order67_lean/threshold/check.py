"""Check the order-67 threshold modules in a fresh, focused Lean environment."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
from tempfile import TemporaryDirectory
from time import perf_counter

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PKG = HERE.relative_to(ROOT)
MANIFEST = json.loads((HERE.parent / "build/dependency_manifest.json").read_text())
REDUCTION = "Basic Degrees Signing TwoTriangles Deletion Completion Finite Stages Host Invariants Presentation NormalForm"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
CLIQUE = Path("FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Clique")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def pinned(path, digest):
    text = path.read_text(encoding="utf-8")
    require(sha256(text.encode()).hexdigest() == digest, f"Source mismatch in {path}")
    return text


def focused_inputs(formal, mathlib, out):
    """Only the H declaration and the five pivot proofs, with all bodies intact."""
    fc = MANIFEST["formal_conjectures"]
    require(fc["revision"] == FORMAL and fc["packages"]["mathlib"] == MATHLIB, "Pins changed")
    deps = json.loads((formal / "lake-manifest.json").read_text())["packages"]
    require({p["name"]: p["rev"] for p in deps} == fc["packages"], "Lake revisions changed")
    for base, revision in ((formal, FORMAL), (mathlib, MATHLIB)):
        if (base / ".git").exists():
            actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=base, text=True)
            require(actual.strip() == revision, f"Wrong revision at {base}")
    pinned(mathlib / "lake-manifest.json",
           "1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03")
    pinned(mathlib / "Mathlib/Combinatorics/SimpleGraph/Clique.lean",
           "85240ba4c91c972d648f58a1dcbcc51ec105720ad791a94f179777685aa26e45")
    pinned(mathlib / "Mathlib/Order/Lattice/Nat.lean",
           "f231ec6e610f9b0f38eaea3fd48730f3d8068eeeadd03668564846bf4dd072c3")
    pinned(formal / CLIQUE.with_suffix(".lean"),
           "83b9b9b4a80fd97165e6770861f9a48e09c9a2aa38beb4addccca71311b05caf")
    problem = pinned(formal / "FormalConjectures/ErdosProblems/151.lean",
                     "0a4ab4edfe859fa1b344cb23bd15a4d17a72cc837b032497e0948b61d0a9c108")
    h = problem[problem.index("namespace Erdos151"):problem.index("/--\nFor a graph")]
    archive = MANIFEST["archive"]
    path = ROOT / archive["name"]
    require(sha256(path.read_bytes()).hexdigest() == archive["sha256"], "Wrong pivot archive")
    member, = [m for m in archive["members"] if m.endswith("_H2_R3.lean")]
    with tarfile.open(path, "r:gz") as tar:
        data = tar.extractfile(member).read()
    require(sha256(data).hexdigest() == archive["members"][member], "Wrong pivot source")
    # Lines 300 through 498 of the pinned R3 source are five consecutive whole proofs.
    proofs = "\n".join(data.decode().splitlines()[299:498])
    require(proofs.count("theorem Erdos151.Pack_Clique151Pivot_") == 5, "Pivot block changed")
    inputs = ("import " + ".".join(CLIQUE.parts) + "\nimport Mathlib.Tactic.Push\n" +
              h + "end Erdos151\nopen Finset SimpleGraph\nopen scoped Classical\n" + proofs + "\n")
    require(not re.search(r"\b(sorry|axiom|admit|native_decide)\b", inputs), "Unexpected input")
    (out / "PinnedInputs.lean").write_text(inputs, encoding="utf-8")
    source = pinned(ROOT / "Order67Reduction.lean",
                    "1d1f556b1a072f7d69104185fe3d0f1b31a71a3f67b3de6445e961022e5fddc7")
    first, body = source.split("\n", 1)
    require(first == "import " + member[:-5].replace("/", "."), "Unexpected pivot import")
    (out / "Order67Reduction.lean").write_text("import PinnedInputs\n" + body, encoding="utf-8")
    print(f"Focused sources: Formal Conjectures {FORMAL}, Mathlib {MATHLIB}", flush=True)


def check_axioms(log):
    names = re.findall(r"^#print axioms (\S+)$", (HERE / "Axioms.lean").read_text(), re.M)
    prefix = "Erdos151.Order67.Threshold."
    wanted = [n if n.startswith("Erdos151.") else prefix + n for n in names]
    reports = re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*"
                         r"\[([^\]]*)\])$", log, re.M)
    require(prefix + "threshold67" in wanted and [n for n, _ in reports] == wanted,
            "Missing, extra or out-of-order axiom reports")
    for n, axioms in reports:
        bad = {a.strip() for a in axioms.split(",") if a.strip()} - ALLOWED
        require(not bad, f"{n} has unexpected axioms {bad}")
    print(f"{len(reports)} transitive axiom reports passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=os.environ.get("LEAN", "lean"))
    options = parser.add_mutually_exclusive_group(required=True)
    options.add_argument("--formal", type=Path, help="Pinned Formal Conjectures source root")
    options.add_argument("--project", action="store_true",
                         help="Use already built project dependencies on LEAN_PATH")
    parser.add_argument("--mathlib", type=Path, help="Pinned Mathlib root with cached imports")
    args = parser.parse_args()
    compiler = shutil.which(args.lean)
    require(compiler, "Supply Lean 4.33.1 with --lean or LEAN")
    args.lean = str(Path(compiler).absolute())
    start = perf_counter()
    version = subprocess.check_output([args.lean, "--version"], text=True)
    print(version.strip(), flush=True)
    require("version 4.33.1," in version and LEAN in version, "Expected pinned Lean 4.33.1")
    with TemporaryDirectory(prefix="threshold67-") as tmp:
        out = Path(tmp).resolve()
        if args.project:
            require(os.environ.get("LEAN_PATH") and not args.mathlib, "Set project LEAN_PATH")
            libs = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
        else:
            formal = args.formal.resolve()
            mathlib = (args.mathlib or formal / ".lake/packages/mathlib").resolve()
            focused_inputs(formal, mathlib, out)
            roots = [mathlib]
            for name in MANIFEST["formal_conjectures"]["packages"]:
                if name == "mathlib":
                    continue
                for source in (mathlib, formal):
                    dep = source / ".lake/packages" / name
                    if (dep / ".lake/build/lib/lean").is_dir():
                        roots.append(dep)
                        break
            libs = [str(p / ".lake/build/lib/lean") for p in roots]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), *libs]))

        def run(module, base=ROOT, consumer=False):
            src = Path(str(module) + ".lean")
            obj = out / src.with_suffix(".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            cmd = [args.lean, "-j1", "-s65536", "--root=" + str(base)]
            if src.parts[0] == "order67_lean":
                cmd += ["-DwarningAsError=true"]
            if not consumer:
                cmd += ["-o", str(obj)]
            t = perf_counter()
            result = subprocess.run([*cmd, str(base / src)], cwd=base, env=env, encoding="utf-8",
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(f"{str(module):52} {perf_counter() - t:.3f} s", flush=True)
            print(result.stdout, end="", flush=True)
            require(result.returncode == 0, f"Lean failed on {src}")
            return result.stdout

        for name in REDUCTION.split():
            run(Path("order67_lean/reduction") / name)
        if not args.project:
            run(CLIQUE, formal)
            run("PinnedInputs", out)
            run("Order67BareEdges")
            run("Order67Reduction", out)
            run("RootedSpokeExtension")
            run("ResidualComparison")
        for name in ("Basic", "Graph", "Host"):
            run(Path("order67_lean/adapters") / name)
        for name in ("Residual", "Attainment", "Comparison", "Threshold", "Tests"):
            run(PKG / name)
        run(PKG / "Consumer", consumer=True)
        check_axioms(run(PKG / "Axioms", consumer=True))
    print(f"Total {perf_counter() - start:.3f} s")


if __name__ == "__main__":
    main()
