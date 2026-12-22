"""Build the focused dependency closure of Master.master67 and audit its consumer."""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TARGET = "order67_lean.master.Consumer"
PREFIX = "Erdos151.Order67.Master."


def load_checker(folder):
    spec = spec_from_file_location(folder, HERE.parent / folder / "check.py")
    checker = module_from_spec(spec)
    spec.loader.exec_module(checker)
    return checker


threshold = load_checker("threshold")
require = threshold.require


def prepare(work, formal, mathlib):
    load_checker("lowerprices").run(work, argparse.Namespace(inputs_only=True))
    gen = work / "generated"
    threshold.focused_inputs(formal, mathlib, gen)
    prices = HERE.parent / "prices34"
    subprocess.run([sys.executable, "-B", prices / "Extract.py", gen], check=True, cwd=ROOT)
    for line in (prices / "generated.sha256").read_text().splitlines():
        digest, name = line.split()
        data = (gen / name).read_bytes()
        require(sha256(data).hexdigest() == digest, f"Generated H34 mismatch in {name}")
        if name in ("Data.lean", "Trial.lean"):
            require(data == (prices / name).read_bytes(), f"Committed H34 mismatch in {name}")
    for script in ("PriceBooks.py", "MakeGrid.py"):
        subprocess.run([sys.executable, "-B", HERE / script, gen], check=True, cwd=ROOT)
    outputs = [f"Prices28E{i}.lean" for i in (8, 24, 40, 56)]
    outputs += [f"Prices29E{i}.lean" for i in (32, 40, 48)] + ["Grid29.lean"]
    for name in outputs:
        require((gen / name).read_bytes() == (HERE / name).read_bytes(),
                f"Generated lower comparison mismatch in {name}")
    return gen


# Keep the graph proofs intact and import just the tactics used by this closure.
# The focused Order67Reduction omits broad, unrelated transitive imports.
TACTICS = (
    "Mathlib.Tactic.Linarith", "Mathlib.Tactic.Positivity", "Mathlib.Tactic.Ring",
    "Mathlib.Tactic.NormNum", "Mathlib.Algebra.BigOperators.Ring.Finset",
    "Mathlib.Algebra.Order.BigOperators.Group.Finset", "Mathlib.Algebra.Group.Action.Defs",
)
EXTRA = {
    "Order67PrivateGroups": ("Mathlib.Data.Finset.Sort",),
    "Order67G11ZeroAtlasSound": ("Mathlib.Data.Fintype.Perm",),
    "Order67Generalisation12AggregateLuna": ("Mathlib.Tactic.Linarith",),
    "Order67G11CoreCharge": ("Mathlib.Tactic.IntervalCases",),
    "Order67Generalisation12WeightedRootLuna": ("Mathlib.Tactic.LinearCombination", "Mathlib.Tactic.Ring"),
    "Order67Generalisation12NeighborFormLuna": ("Mathlib.Tactic.LinearCombination", "Mathlib.Tactic.Ring"),
}


def imports(names):
    return "".join(f"import {name}\n" for name in names)


def focus_contact(name, gen):
    src = Path(name + ".lean")
    text = (ROOT / src).read_text(encoding="utf-8")
    text = imports(EXTRA.get(name, ())) + text.replace("import Mathlib.Tactic\n", imports(TACTICS))
    if name == "Order67G11CoreSizeNineSound":
        # Nine-position matching uses no_adj_on_common_pair, not the core-order argument.
        old = "import Order67G11CoreFacts\n"
        require(text.count(old) == 1, "Unexpected nine-position imports")
        text = text.replace(old, imports((
            "Order67Generalisation11SmallCoreColouring", "Order67Reduction",
            "Mathlib.Combinatorics.SimpleGraph.DegreeSum", "Mathlib.Data.Finset.Sort",
            "Mathlib.Tactic.IntervalCases",
        )))
    if name == "Order67G11CoreExcessSound":
        # The only further dependency via CoreFacts is this three-line predicate.
        src8 = (ROOT / "Order67Generalisation14DegreeEightProof.lean").read_text(encoding="utf-8")
        start = src8.index("def NearBipartite ")
        predicate = src8[start:src8.index("theorem nearBipartite_adapted ", start)]
        require(len(predicate.strip().splitlines()) == 3, "Unexpected NearBipartite definition")
        marker = "namespace Erdos151.Order67.G11Core.Excess"
        require(text.count(marker) == 1, "Unexpected excess namespace")
        text = text.replace(marker, "namespace DegreeEight\nopen SimpleGraph\n" +
                            predicate + "end DegreeEight\n" + marker)
    (gen / src).write_text(text, encoding="utf-8")


def sources(gen):
    files = {}
    deps = TopologicalSorter()

    def visit(name):
        if name in files:
            return
        src = Path(*name.split(".")).with_suffix(".lean")
        if re.fullmatch(r"Order67\w+", name):
            focus_contact(name, gen)
        base = gen if (gen / src).is_file() else ROOT
        text = (base / src).read_text(encoding="utf-8")
        files[name] = (base, src)
        children = []
        for dep in re.findall(r"^import\s+([\w.]+)", text, re.M):
            if (dep.startswith("order67_lean.") or re.fullmatch(r"Price\d\d", dep) or
                    (re.fullmatch(r"Order67\w+", dep) and dep not in {"Order67BareEdges", "Order67Reduction"})):
                visit(dep)
                children.append(dep)
            else:
                require(dep in {"Init", "Batteries.Tactic.OpenPrivate", "Lean.Elab.Tactic.Omega", "RootedSpokeExtension",
                                "Order67BareEdges", "Order67Reduction",
                                "ResidualComparison"} or dep.startswith("Mathlib."),
                        f"Unexpected dependency {dep}")
        deps.add(name, *children)

    visit(TARGET)
    deps.prepare()
    return files, deps


def declarations():
    """Public theorems in these files, including nested and dotted names."""
    for path in sorted(HERE.glob("*.lean")):
        scopes = []
        for line in path.read_text(encoding="utf-8").splitlines():
            if start := re.match(r"^namespace ([\w.]+)", line):
                scopes.append(start[1])
            elif end := re.match(r"^end ([\w.]+)", line):
                require(scopes and scopes.pop() == end[1], f"Unexpected namespace in {path}")
            elif proof := re.match(r"^(?:@\[.*?\] )?(?:theorem|lemma) ([\w.']+)", line):
                name = ".".join([*scopes, proof[1]])
                require(name.startswith(PREFIX), f"Unexpected declaration {name} in {path}")
                yield name
        require(not scopes, f"Unclosed namespace in {path}")


def audit(log):
    expected = re.findall(r"^#print axioms (\S+)$", (HERE / "Consumer.lean").read_text(), re.M)
    declared = list(declarations())
    require(PREFIX + "master67" in expected and sorted(expected) == sorted(declared),
            "Check all master theorems in Consumer.lean")
    reports = re.findall(r"^'([^']+)' (?:does not depend on any axioms|"
                         r"depends on axioms:\s*\[([^\]]*)\])$", log, re.M)
    require([n for n, _ in reports] == expected, "Missing or unexpected axiom reports")
    for name, names in reports:
        bad = {a.strip() for a in names.split(",") if a.strip()} - threshold.ALLOWED
        require(not bad, f"{name} depends on {bad}")
    print(f"{len(reports)} master axiom reports passed")


def build(work, args):
    formal = args.formal.resolve()
    mathlib = (args.mathlib or formal / ".lake/packages/mathlib").resolve()
    compiler = shutil.which(args.lean)
    require(compiler, "Set LEAN to the pinned compiler")
    lean = str(Path(compiler).absolute())
    version = subprocess.check_output([lean, "--version"], text=True)
    require("version 4.33.1," in version and threshold.LEAN in version, "Expected Lean 4.33.1")
    print(version.strip(), flush=True)
    gen = prepare(work, formal, mathlib)
    files, deps = sources(gen)
    out = work / "objects"
    roots = [mathlib]
    for name in threshold.MANIFEST["formal_conjectures"]["packages"]:
        if name != "mathlib":
            for base in (mathlib, formal):
                dep = base / ".lake/packages" / name
                if (dep / ".lake/build/lib/lean").is_dir():
                    roots.append(dep)
                    break
    libs = [str(root / ".lake/build/lib/lean") for root in roots]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), *libs]))

    def compile_file(base, src, project=False):
        obj = out / src.with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        if args.reuse and project and src.parent != HERE.relative_to(ROOT):
            old = args.reuse / src.with_suffix(".olean")
            require(old.is_file(), f"Missing reusable object {old}")
            shutil.copyfile(old, obj)
            return
        cmd = [lean, "-j1", "-s65536", "--root=" + str(base)]
        if project and not (src.parent == Path(".") and src.stem.startswith("Order67")):
            cmd += ["-DwarningAsError=true", "-DElab.async=false"]
        proc = subprocess.run([*cmd, "-o", str(obj), str(base / src)], cwd=base, env=env,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8")
        if proc.returncode or src.parent == HERE.relative_to(ROOT):
            print(src, proc.stdout, sep="\n", flush=True)
        proc.check_returncode()
        if src == HERE.relative_to(ROOT) / "Consumer.lean":
            audit(proc.stdout)

    historic = sum(src.parent == Path(".") and src.stem.startswith("Order67")
                   for _, src in files.values())
    print(f"{len(files)} project modules including {historic} historical contact modules. "
          f"Reuse directory = {args.reuse}", flush=True)
    for base, name in [(formal, threshold.CLIQUE), (gen, "PinnedInputs"),
                       (ROOT, "Order67BareEdges"), (gen, "Order67Reduction"),
                       (ROOT, "RootedSpokeExtension"), (ROOT, "ResidualComparison")]:
        compile_file(base, Path(name).with_suffix(".lean"))
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        running = {}
        finished = 0
        while deps.is_active():
            for name in deps.get_ready():
                running[pool.submit(compile_file, *files[name], True)] = name
            for future in wait(running, return_when=FIRST_COMPLETED).done:
                future.result()
                deps.done(running.pop(future))
                finished += 1
                if finished % 50 == 0:
                    print(f"{finished}/{len(files)}", flush=True)
    print(f"Verified {TARGET} ({finished} project modules, 6 focused prerequisites)")


if __name__ == "__main__":
    require(__debug__, "Enable Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--formal", type=Path, required=True, help="Pinned Formal Conjectures source")
    parser.add_argument("--mathlib", type=Path, help="Pinned Mathlib with cached dependencies")
    parser.add_argument("--lean", default=os.environ.get("LEAN", "lean"))
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--reuse", type=Path, metavar="OLEAN_ROOT",
                        help="Trust prebuilt non-master project objects from this exact checkout")
    with TemporaryDirectory(prefix="master67-") as tmp:
        build(Path(tmp).resolve(), parser.parse_args())
