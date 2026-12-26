"""Compile the standalone extension from scratch using Lean134's dependencies."""
import argparse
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
ENDPOINT = ("Compute147", "Endpoint147")
DATA_ONLY = {"Bid147", "Bids147"}
# Both endpoint files print within Erdos151.Cap19. The pretty printer may
# abbreviate the generated name relative to the enclosing namespace.
NATIVE = "checked147._native.native_decide.ax_1_1"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(*cmd):
    result = subprocess.run(cmd, cwd=ROOT / "lean", stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    print(result.stdout.rstrip(), flush=True)
    result.check_returncode()
    return result.stdout


def build(output, deps, replay, endpoint):
    from encode147 import encode
    if (ROOT / "lean/Bids147.lean").read_text(encoding="utf-8") != encode():
        raise RuntimeError("Regenerate the price literals with python3 -B encode147.py")
    modules = MODULES + (ENDPOINT if endpoint else ())
    sources = {f.stem for f in (ROOT / "lean").glob("*.lean")}
    if sources != set(MODULES + ENDPOINT):
        raise RuntimeError("Source inventory differs from the audit list")
    for name in ("AdaptiveCap", "CompareInfra", "CompareGraph", "WitnessProject", "HostBound", "Lift"):
        if not (deps / (name + ".olean")).is_file():
            raise FileNotFoundError(f"Missing {name}.olean in {deps}. Build Lean134 first.")
    search = [str(output), str(deps)]
    search.extend(str(Path(s).resolve()) for s in os.getenv("LEAN_PATH", "").split(os.pathsep) if s)
    os.environ["LEAN_PATH"] = os.pathsep.join(search)
    if "version 4.33.1," not in run("lean", "--version"):
        raise RuntimeError("Use the Lean134 toolchain")
    for name in modules:
        print("Checking", name, flush=True)
        file = name + ".lean"
        log = run("lean", "-j1", "-o", str(output / (name + ".olean")), file)
        count = (ROOT / "lean" / file).read_text(encoding="utf-8").count("#print axioms ")
        reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)
        if (count == 0) != (name in DATA_ONLY) or count != len(reports) or "warning:" in log:
            raise RuntimeError(f"{name} has warnings or missing axiom reports")
        for report in reports:
            used = {s.strip() for s in report.split(",")}
            if name in ENDPOINT:
                native = used.intersection({NATIVE, "Erdos151.Cap19." + NATIVE})
                if len(native) != 1:
                    raise RuntimeError(f"Missing the explicit compiler dependency in {name}")
                used.difference_update(native)
            if not used <= ALLOWED:
                raise RuntimeError(f"Unexpected axioms in {name}: {report}")
    if replay:
        for name in modules:
            msg = run("leanchecker", "-v", name)
            if f"replaying {name}" not in msg:
                raise RuntimeError(f"No replay for {name}")
    print(f"Passed {len(modules)} modules" + (" including leanchecker replay" if replay else ""))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--deps", type=Path, required=True, help="Lean134 project build directory")
    parser.add_argument("--replay", action="store_true", help="also run leanchecker on each module")
    parser.add_argument("--endpoint", action="store_true",
                        help="also run the single native_decide check and build the endpoint")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="adaptive19-") as output:
        build(Path(output), args.deps.resolve(), args.replay, args.endpoint)
