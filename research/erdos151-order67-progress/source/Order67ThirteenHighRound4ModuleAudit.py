"""Audit changed Lean modules against an already compiled Mod import closure.

Run from the repository root with LEAN_PATH set to that build's object paths.
The output includes every constant exported in each project's module data,
including private helpers and generated declarations.
"""
import argparse
import graphlib
import re
import subprocess
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--base", default="5b657996285b5811cb51332d53d73f34ed164f16")
parser.add_argument("--revision", default="HEAD")
parser.add_argument("--include", type=Path, help="Additional module names, one per line")
parser.add_argument("--output-dir", type=Path, default=Path(".local/order67-thirteen-high/round4-lead"))
parser.add_argument("--lean", type=Path, default=Path("open-math-agents/.oma/toolchain/bin/lean.exe"))
parser.add_argument("--source-only", action="store_true", help="Check source resolution and acyclicity, then exit")
args = parser.parse_args()

root = Path.cwd()
out = args.output_dir.resolve()
out.mkdir(parents=True, exist_ok=True)
paths = subprocess.check_output(
    ["git", "diff", "--diff-filter=ACMRT", "--name-only", "-z", args.base, args.revision, "--", "*.lean"]
).decode("utf8").split("\0")
modules = {name[:-5].replace("/", ".") for name in paths if name}
if args.include:
    modules.update(args.include.read_text("utf-8-sig").splitlines())
targets = sorted(modules - {"Mod", ""})
if not targets or not all(re.fullmatch(r"[A-Za-z0-9_.]+", n) for n in targets):
    parser.error("Expected a nonempty list of valid Lean module names")

# Verify the checked-in import structure even when the compiler uses existing
# object files. A stale object can retain an older module's dependency list.
replays = subprocess.check_output(["git", "ls-files", "-z", "--", "order67_*/*.lean"]).decode("utf8").split("\0")
build = root / ".local/order67-thirteen-high/cutoff-build"
source_dirs = [
    root,
    root / "order67_seventeen_triangle_free_twelve_replay/extension",
    root / "order67_residual_sixteen_replay/Lean",
    root / "order67_eighteen_edge49_far27_replay/Lean",
    root / "order67_eighteen_edge49_far27_atlas_replay/Lean",
    build / "eighteen-rup-sources",
    *sorted((build / "far26-sources").glob("**/")),
    *sorted({(root / path).parent for path in replays if path}),
]
from functools import lru_cache

@lru_cache(maxsize=None)
def is_project_source(name):
    suffix = Path(*name.split(".")).with_suffix(".lean")
    return any((directory / suffix).is_file() for directory in source_dirs)

imports = {}
pending = ["Mod", *targets]
while pending:
    module = pending.pop()
    if module in imports:
        continue
    suffix = Path(*module.split(".")).with_suffix(".lean")
    path = next((directory / suffix for directory in source_dirs if (directory / suffix).is_file()), None)
    if path is None:
        raise SystemExit(f"Missing project source for {module}")
    names = re.findall(r"(?m)^(?:public )?import\s+([\w.]+)\b", path.read_text("utf-8-sig"))
    dependencies = [
        name for name in names
        if name.startswith("Order67") or is_project_source(name)
    ]
    imports[module] = dependencies
    pending.extend(dependencies)
try:
    tuple(graphlib.TopologicalSorter(imports).static_order())
except graphlib.CycleError as error:
    raise SystemExit("Cycle in project source imports: " + " -> ".join(error.args[1])) from error
print(f"Resolved {len(imports)} project source modules in acyclic order.", flush=True)
if args.source_only:
    raise SystemExit(0)

source = "import Mod\nimport Lean.Util.CollectAxioms\n\n"
source += "open Lean Elab Command\nset_option maxRecDepth 16000\nset_option maxHeartbeats 0\n\nrun_cmd do\n"
source += '  let requested := "'+" ".join(targets)+'".splitOn " "\n'
source += """  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut checked := 0
  for label in requested do
    let mod := label.toName
    let some idx := env.getModuleIdx? mod | throwError "Audit module missing: {mod}"
    let data := env.header.moduleData[idx.toNat]!
    IO.println s!"MODULE {mod} {data.constNames.size}"
    for decl in data.constNames do
      let uses ← collectAxioms decl
      for ax in uses do
        unless allowed.contains ax do
          throwError "Undeclared audit dependency: {decl} uses {ax}"
      IO.println s!"CONSTANT {decl} {uses}"
      checked := checked + 1
  IO.println s!"VERIFIED {requested.length} modules and {checked} constants"
"""
src = out / "DeltaAudit.lean"
log = out / "DeltaAudit.log"
src.write_text(source, encoding="utf8")
with log.open("wb") as stream:
    result = subprocess.run(
        [str(args.lean.resolve()), "-j1", f"--root={root}", str(src)],
        stdout=stream, stderr=subprocess.STDOUT,
    )
report = log.read_text("utf8")
blocks = re.findall(r"(?m)^MODULE (\S+) (\d+)$", report)
count = sum(int(n) for _, n in blocks)
verified = (
    result.returncode == 0
    and [name for name, _ in blocks] == targets
    and sum(line.startswith("CONSTANT ") for line in report.splitlines()) == count
    and f"VERIFIED {len(targets)} modules and {count} constants" in report.splitlines()
)
if not verified:
    raise SystemExit(f"Audit failed. See {log}\n{report[-1200:]}")
print(f"Verified {len(targets)} modules and {count} constants. Full report in {log}")
