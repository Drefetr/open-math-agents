"""Compile the standalone extension from scratch using Lean134's dependencies."""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = (
    "Trace19", "Touch", "WeightedTouch", "Prefix19", "Untouched",
    "VariableCost", "Schedule", "Revenue", "BareLoad", "Terminal",
    "Comparison19", "Order147",
    "InactiveLoad", "BudgetTouch", "Capacity", "ReserveSurvivors", "RouteBase",
    "JointLoss", "FlightCost", "RoutePrices", "JointPayment", "RouteMean",
    "CoupledLoad", "LoadLedger", "Intrinsic20", "Route147",
    "Selection", "PrefixEnergy", "SeriesPrice", "Peak147", "Host147", "Terminal147",
    "Bid147", "HostPrice", "TerminalPrice", "Suffix147", "GroupPrice",
    "CutPrice", "Balance147", "Grid147", "Bids147", "Gate147",
)
CORE = ("PriceModel", "PriceChecker", "PriceGenerator", "PriceTest", "Price147",
        "PriceWord", "PriceRows", "PriceAxes", "PriceSheet")
ENDPOINT = ("Compute147", "Endpoint147")
REQUIRED = {
    "Compute147": {"checked147", "covered147"},
    "Endpoint147": {"no_cap19_147", "no_cap19_of_147_le", "twenty"},
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
DIRECTIONS = tuple(f"PriceD{i}" for i in range(1, 62))
SUPPORTS = tuple(f"PriceS{s}" for s in range(20, 148))
MANIFEST = ROOT / "PriceSources.sha256"


def run(*cmd, cwd=ROOT):
    result = subprocess.run(cmd, cwd=cwd, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    if result.returncode:
        print(result.stdout, flush=True)
        result.check_returncode()
    return result.stdout


def inventory(directory):
    return "".join(f"{hashlib.sha256(f.read_bytes()).hexdigest()}  {f.name}\n"
                   for f in sorted(directory.glob("*.lean")))


def generate(directory):
    print(run("python3", "-B", "trajectory.py"), flush=True)
    run("node", "Replay147.js", "--test")
    for folder, flags in ((directory, ("--direct",)), (directory.parent / "repeat", ())):
        run("node", "Replay147.js", folder, "prices147.json", "lean/Comparison19.lean", *flags)
        if inventory(folder) != MANIFEST.read_text():
            raise RuntimeError(f"Generated sources differ from {MANIFEST.name}")
        report = json.loads((folder / "replay.json").read_text())
        if (report["pairs"], report["count"], report["scores"], report["worst"]) != (
                8256, 255936, 15612096,
                dict(s=33, k=13, m=-10, direction=41, margin="27514")):
            raise RuntimeError("Arithmetic replay differs from the original grid")
    generated = {f.stem for f in directory.glob("*.lean")}
    inputs = sorted(m for m in generated if m.startswith("PriceInput") and m != "PriceInputs")
    expected = {*inputs, "PriceInputs", "PriceValues", *DIRECTIONS, "PriceSelect", *SUPPORTS, "PriceAll"}
    if len(inputs) != 53 or generated != expected:
        raise RuntimeError("Incomplete generated inventory")
    return inputs


def audit(name, source, log):
    count = source.count("#print axioms ")
    reports = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log)
    data = name in {"Bid147", "Bids147", "PriceValues"} or (
        name.startswith("PriceInput") and name != "PriceInputs")
    if (count == 0) != data or count != len(reports) or "warning:" in log:
        raise RuntimeError(f"{name} has warnings or missing axiom reports\n{log}")
    if name in REQUIRED and {n for n, _ in reports} != {
            "Erdos151.Cap19." + n for n in REQUIRED[name]}:
        raise RuntimeError(f"Missing endpoint axiom report in {name}")
    for theorem, axioms in reports:
        used = {s.strip() for s in axioms.split(",") if s.strip()}
        if not used <= ALLOWED:
            raise RuntimeError(f"Unexpected axioms for {theorem}: {axioms}")


def build(output, deps, replay, endpoint, jobs):
    from encode147 import encode
    source = ROOT / "lean"
    if (source / "Bids147.lean").read_text() != encode():
        raise RuntimeError("Regenerate the price literals with python3 -B encode147.py")
    if inventory(ROOT / "generated") != MANIFEST.read_text():
        raise RuntimeError("Tracked certificates differ from PriceSources.sha256")
    if {f.stem for f in source.glob("*.lean")} != set(MODULES + CORE + ENDPOINT):
        raise RuntimeError("Source inventory differs from the audit list")
    for name in ("AdaptiveCap", "CompareInfra", "CompareGraph", "WitnessProject", "HostBound", "Lift"):
        if not (deps / (name + ".olean")).is_file():
            raise FileNotFoundError(f"Missing {name}.olean in {deps}. Build Lean134 first.")
    search = [str(output), str(deps)]
    search.extend(str(Path(s).resolve()) for s in os.getenv("LEAN_PATH", "").split(os.pathsep) if s)
    os.environ["LEAN_PATH"] = os.pathsep.join(search)
    version = run("lean", "--version")
    print(version, flush=True)
    if "version 4.33.1," not in version:
        raise RuntimeError("Use the Lean134 toolchain")
    generated = output / "generated"
    groups = [(m,) for m in MODULES + CORE]
    if endpoint:
        inputs = generate(generated)
        groups.extend([inputs + ["PriceValues"], ["PriceInputs"], DIRECTIONS, ["PriceSelect"],
                       SUPPORTS, ["PriceAll"], ["Compute147"], ["Endpoint147"]])

    def compile_one(name):
        path = source if name in MODULES + CORE + ENDPOINT else generated
        file = name + ".lean"
        log = run("lean", "-j1", "-s65536", "-o", output / (name + ".olean"), file, cwd=path)
        audit(name, (path / file).read_text(), log)
        print("Checking", name, log.rstrip(), sep="\n", flush=True)
        if replay:
            msg = run("leanchecker", "-v", name, cwd=source)
            if f"replaying {name}" not in msg.splitlines():
                raise RuntimeError(f"No replay for {name}")
            print(msg.rstrip(), flush=True)

    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        for group in groups:
            list(pool.map(compile_one, group))
    print(f"Passed {sum(map(len, groups))} modules" + (" including leanchecker replay" if replay else ""))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--deps", type=Path, required=True, help="Lean134 project build directory")
    parser.add_argument("--replay", action="store_true", help="also run leanchecker on each module")
    parser.add_argument("--endpoint", action="store_true", help="reproduce and prove the full grid")
    parser.add_argument("--jobs", type=int, default=1, help="independent certificate workers")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="adaptive19-") as output:
        build(Path(output).resolve(), args.deps.resolve(), args.replay, args.endpoint, args.jobs)
