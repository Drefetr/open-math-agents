#!/usr/bin/env bash
# Rebuild from git source objects. The independent audit of 58 gets its own directory.
set -euo pipefail
export LC_ALL=C LEAN_NUM_THREADS=2
unset LEAN_PATH
src=$(cd "$(dirname "$0")" && pwd)
repo=$(git -C "$src" rev-parse --show-toplevel)
math=$(cd "$1" && pwd)
pin=0df444a360eaa60ab8c11dca51a86af692955474
dep=d387151802181d2f64e2ba4bb207ea3619ef379e
test "$(git -C "$math" rev-parse HEAD)" = "$pin"
git -C "$math" diff --exit-code HEAD --
paths=$(cd "$math" && lake env printenv LEAN_PATH)
bin=$(cd "$math" && lean --print-prefix)/bin
"$bin/lean" --version | grep -F 'version 4.33.1,'
echo "mathlib $pin"
echo "HostPrice $dep"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp/58" "$tmp/build"
git -C "$repo" archive "$dep:RamseyRelative/Parallel/58-audit" | tar -xC "$tmp/58"
if [[ "$#" = 2 && "$2" = --audit58 ]]; then
  bash "$tmp/58/check-lean.sh" "$math" > "$tmp/run58"
  diff -u "$tmp/58/Lean.txt" "$tmp/run58"
  echo 'Independent Audit58 replay matched Lean.txt' >&2
elif [[ "$#" != 1 ]]; then
  echo 'Usage: bash replay.sh MATHLIB [--audit58]' >&2
  exit 2
fi
cp "$tmp/58/"*.lean "$tmp/build/"
cp "$src/Leaves73.lean" "$src/Audit73.lean" "$tmp/build/"
cd "$tmp/build"
export LEAN_PATH="$PWD:$paths"
sha256sum Leaves73.lean Audit73.lean
# The dependency order is from the pinned check-lean.sh, stopping at HostPrice.
for mod in PriceIndex CubeBase CubeConnect CubeDiameterUnion CubeDiameter CubeGeometry \
  CubeHomes CubeMajority CubeDesign GroupBase GroupDamage GroupProfile GroupLower \
  OuterBase OuterCap CubeSupport GroupPair GroupChoice StarGraph StarTrace BareModel \
  SidePrice ExtensionGraph ActualPrice RootWalk HostCap LayerResponse SelectorData \
  Pentagons SenderCentre Signing SignalLinks HostData HostPrice Leaves73 Audit73; do
  echo "checking $mod"
  timeout 240 "$bin/lean" -j2 -DwarningAsError=true -o "$mod.olean" "$mod.lean" | tee "$mod.out"
done
python3 -B - <<'PY'
import re
from pathlib import Path
source = Path("Leaves73.lean").read_text(encoding="utf-8")
audit = Path("Audit73.lean").read_text(encoding="utf-8")
stack, public = [], []
for line in source.splitlines():
    if line.startswith("namespace "):
        stack.append(line.split()[1])
    if line.startswith("section "):
        stack.append("")
    if line.startswith("end "):
        stack.pop()
    if line.startswith("theorem "):
        public.append(".".join([s for s in stack if s] + [line.split()[1]]))
names = re.findall(r"^#print axioms (\S+)$", audit, re.M)
checks = re.findall(r"^#check (\S+)$", audit, re.M)
if stack or not public or set(public) - set(names) or names != checks:
    raise SystemExit("public statement coverage failed")
allowed = {"propext", "Classical.choice", "Quot.sound"}
seen = []
for line in Path("Audit73.out").read_text(encoding="utf-8").splitlines():
    if not line.startswith("'"):
        continue
    m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)", line)
    if not m or (m[2] and not set(m[2].split(", ")) <= allowed):
        raise SystemExit("unexpected axiom report " + line)
    seen.append(m[1])
if not names or seen != names:
    raise SystemExit("missing or out-of-order reports")
print(len(public), "public theorems covered,", len(seen), "axiom reports checked")
PY
for mod in Leaves73 Audit73; do
  timeout 240 "$bin/leanchecker" -v "$mod"
done
timeout 900 "$bin/leanchecker" -v --fresh Audit73
echo "kernel replay passed"
