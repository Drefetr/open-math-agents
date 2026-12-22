"""Check the parameter first. Only --live uses the genuine historical module."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from time import monotonic

from Closure import (BUILD, DECL, HERE, PACKAGE, ROOT, TARGET, TOOLCHAIN, digest, focused,
                     historical_graph, inputs, require)

LEAN = os.environ.get("LEAN", "lean")
NS = "Erdos151.Order67.Endpoint25."
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PREFIX = "Erdos151.Order67."
CHECKS = {
    "OriginalCheck": [NS + x for x in ["transport", "endpoint_iff", "Through25", "floor26", "lower33"]] +
                     [PREFIX + "Threshold.combine"],
    "Consumer": [NS + x for x in ["Safe25", "graphInterface", "exact_statement", "exclude25_of_safe", "apply25", "boundary", "only26"]],
    "Probe": [NS + "Probe." + x for x in ["historicalCount", "historicalSafe", "of_historical",
                                          "apply_signature"]],
    "CheckEndpoint": [DECL] + [NS + x for x in ["historicalCount", "historicalSafe",
                                               "of_historical", "exclude25"]],
}


def audit(test, output):
    reports = re.findall(
        r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])$",
        output, re.M)
    require([n for n, _ in reports] == CHECKS[test], f"Missing or unexpected reports in {test}")
    for n, used in reports:
        extra = {a.strip() for a in used.split(",") if a.strip()} - ALLOWED
        require(not extra, f"{n} uses {extra}")
    print(f"Audited {test}, {len(reports)} reports", flush=True)


def compile_one(module, srcroot, work, paths):
    rel = Path(*module.split(".")).with_suffix(".lean")
    src = srcroot / rel
    obj = work / "obj" / rel.with_suffix(".olean")
    obj.parent.mkdir(parents=True, exist_ok=True)
    cmd = [LEAN, "-j1", "-s65536", "-DwarningAsError=true", "--root=" + str(srcroot),
           "-o", str(obj), str(src)]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [work / "obj", *paths])))
    print(f"Checking {module}", flush=True)
    t = monotonic()
    result = subprocess.run(cmd, env=env, cwd=ROOT, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, encoding="utf8")
    log = result.stdout
    print(log, end="", flush=True)
    print(f"{module} {monotonic()-t:.3f} s, return code {result.returncode}", flush=True)
    (work / (module + ".log")).write_text(log, encoding="utf8")
    result.check_returncode()
    require("sorryAx" not in log, f"Unexpected sorryAx in {module}")
    test = module.rsplit(".", 1)[-1]
    if module.startswith(PACKAGE) and test in CHECKS:
        audit(test, log)


def probe_source():
    # Only the declaration's type and two definitions. No proof is imported here.
    def source(name, sha):
        s = (ROOT / (name + ".lean")).read_text(encoding="utf8")
        require(digest(s.encode()) == sha, "Changed source " + name)
        return s

    defs = source("Order67Reduction",
                  "1d1f556b1a072f7d69104185fe3d0f1b31a71a3f67b3de6445e961022e5fddc7")
    target = source(TARGET, "2f934b7d8af7884f9f781d90623d242d06fd911f7ace2960abc62ec3f8361926")
    body = defs[defs.index("noncomputable def highCount"):defs.index("theorem safe_iff_transversal")]
    start = target.index("theorem " + DECL.split(".")[-1])
    signature = target[target.index("{G :", start):target.index(" := by", start)]
    names = (HERE / "Names.lean.in").read_text(encoding="utf8")
    names = names.split("open Exterior41 (Host)\n", 1)[1].split("end Erdos151.Order67.Endpoint25")[0]
    signature = signature.replace("(h4 :", "(_h4 :").replace("(hc :", "(_hc :")
    signature = signature.replace(" :\n    ∃ T", ",\n    ∃ T")
    return f"""import order67_lean.endpoint25.Bridge
namespace Erdos151.Order67.Endpoint25.Probe
open Finset SimpleGraph
open Exterior41 (Host)
{body}
{names}
theorem apply_signature (endpoint : ∀ {signature}) :
    ∀ G : Host, Reduction.K4Free G → Reduction.Cap G → Reduction.highCount G ≤ 25 → False :=
  of_historical @endpoint
#print axioms historicalCount
#print axioms historicalSafe
#print axioms of_historical
#print axioms apply_signature
end Erdos151.Order67.Endpoint25.Probe
"""


def public_copy(source):
    # Only the temporary copy uses the module system. The exposed body of
    # withoutEdge refers to both names. Retain their entire definitions.
    lines = source.splitlines(keepends=True)
    count = next(i for i, s in enumerate(lines) if not s.startswith("import "))
    header = "module\n" + "".join("public " + s for s in lines[:count])
    body = "".join(lines[count:]).replace("private def samePair ", "def samePair ")
    body = body.replace("private theorem samePair.flip ", "theorem samePair.flip ")
    return header + "\n@[expose] public section\n" + body


def generated(name, work, paths, compact=False):
    dst = work / "src" / HERE.relative_to(ROOT) / (name + ".lean")
    dst.parent.mkdir(parents=True, exist_ok=True)
    if name == "Probe":
        print("Isolated definition and signature probe only. No historical import.", flush=True)
        source = probe_source()
        dst.write_text(public_copy(source) if compact else source, encoding="utf8")
    else:
        shutil.copyfile(HERE / (name + ".lean.in"), dst)
    compile_one(PACKAGE + name, work / "src", work, paths)


def live_paths(formal, build, reductions):
    pin = inputs()["formal_conjectures"]
    lake = formal / ".lake"
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=formal, text=True).strip()
    require(revision == pin["revision"], "Wrong Formal Conjectures revision")
    packages = json.loads((formal / "lake-manifest.json").read_bytes())["packages"]
    require({p["name"]: p["rev"] for p in packages} == pin["packages"], "Wrong Lake package pins")
    problem = formal / "FormalConjectures/ErdosProblems/151.lean"
    require(digest(problem.read_text(encoding="utf8").encode()) ==
            "0a4ab4edfe859fa1b344cb23bd15a4d17a72cc837b032497e0948b61d0a9c108",
            "Wrong problem 151 source")
    meta = json.loads((build / "manifest.json").read_bytes())
    require(meta["formal_revision"] == revision and meta["target"] == TARGET, "Wrong build")
    require(meta["options"] == ["-j1", "-s65536"] and TOOLCHAIN in meta["version"],
            "Unexpected historical options/compiler")
    for field, path in [("official_problem", "build/lib/lean/FormalConjectures/ErdosProblems/151.olean"),
                        ("mathlib", "packages/mathlib/.lake/build/lib/lean/Mathlib.olean")]:
        actual = digest((lake / path).read_bytes())
        require(actual == meta[field + "_sha256"], f"Stale {field} object")
        if actual != pin[field + "_olean"]["sha256"]:
            print(f"{field} local object {actual} differs from the historical Windows hash")
            # A fresh platform build can have different bytes. Check the source revisions.
            for repo, rev in [(formal, revision)] + [
                    (lake / "packages" / n, r) for n, r in pin["packages"].items()]:
                head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True)
                require(head.strip() == rev, f"Package revision changed at {repo}")
                subprocess.run(["git", "diff", "--quiet", "HEAD", "--", "*.lean", "lean-toolchain",
                                "lake-manifest.json"], cwd=repo, check=True)
    historical_graph(reductions, meta["revision"])
    subprocess.run([sys.executable, "-B", str(BUILD / "VerifyNarrowBuild.py"),
                    "--build", str(build), "--reductions", str(reductions)], check=True)
    return [build / "obj", lake / "build/lib/lean",
            *sorted((lake / "packages").glob("*/.lake/build/lib/lean"))]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    for mode in ("plan", "original", "bridge", "public", "live"):
        group.add_argument("--" + mode, action="store_true")
    parser.add_argument("--formal", type=Path)
    parser.add_argument("--build", type=Path)
    parser.add_argument("--out", type=Path, help="New external directory, defaults to temporary")
    args = parser.parse_args()
    t = monotonic()
    version = subprocess.check_output([LEAN, "--version"], text=True).strip()
    require(TOOLCHAIN in version and "version 4.33.1," in version, "Wrong Lean")
    print(version, flush=True)
    if args.out:
        work = args.out.resolve()
        require(not work.is_relative_to(ROOT), "Choose a new directory outside the checkout")
        work.mkdir(parents=True, exist_ok=False)
    else:
        work = Path(tempfile.mkdtemp(prefix="endpoint25-"))
    print("External output", work, flush=True)
    if args.plan or args.live:
        historical_graph(work / "red", "HEAD")
    if not args.plan:
        order, external = focused("OriginalCheck" if args.original else "Consumer")
        if args.live:
            require(args.formal and args.build, "Use --formal and --build with --live")
            paths = live_paths(args.formal.resolve(), args.build.resolve(), work / "red")
        else:
            paths = [] if args.original else [
                Path(x).resolve() for x in os.environ.get("LEAN_PATH", "").split(os.pathsep) if x]
        for mod in sorted(external):
            obj = Path(*mod.split(".")).with_suffix(".olean")
            require(sum((p / obj).is_file() for p in paths) == 1, f"Expected one {obj}")
        if args.public:
            print("Public-module copy check only. No project object reuse.", flush=True)
        for mod, rel in order.items():
            if args.live and mod == "Order67BareEdges":
                continue  # Already verified in the real historical closure.
            srcroot = ROOT
            if args.public:
                srcroot = work / "src"
                (srcroot / rel).parent.mkdir(parents=True, exist_ok=True)
                (srcroot / rel).write_text(public_copy((ROOT / rel).read_text(encoding="utf8")),
                                           encoding="utf8")
            compile_one(mod, srcroot, work, paths)
        if args.bridge or args.public:
            generated("Probe", work, paths, args.public)
        if args.live:
            for name in ("Names", "Endpoint", "CheckEndpoint"):
                generated(name, work, paths)
    print(f"Passed {monotonic()-t:.3f} s", flush=True)


if __name__ == "__main__":
    main()
