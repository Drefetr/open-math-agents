#!/usr/bin/env bash
# Rebuild the original host modules and every local source in an empty directory.
set -euo pipefail
export LC_ALL=C LEAN_NUM_THREADS=2
unset LEAN_PATH
src=$(cd "$(dirname "$0")" && pwd)
repo=$(git -C "$src" rev-parse --show-toplevel)
math=$(cd "${1:?usage: bash replay.sh MATHLIB [--audit58]}" && pwd)
pin() {
  python3 -B -c 'import json, sys
print(json.load(open(sys.argv[1]))[sys.argv[2]][sys.argv[3]])' "$src/Pins.json" "$1" "$2"
}
test "$(git -C "$math" rev-parse HEAD)" = "$(pin toolchain mathlib)"
git -C "$math" diff --exit-code HEAD --
paths=$(cd "$math" && lake env printenv LEAN_PATH)
bin=$(cd "$math" && lean --print-prefix)/bin
"$bin/lean" --version | grep -F "version $(pin toolchain lean)," | grep -F "$(pin toolchain lean_commit)"
echo "mathlib $(pin toolchain mathlib)"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp/58" "$tmp/build"
for dep in HostPrice Leaves73 R6Contracts; do
  sha=$(pin "$dep" commit)
  rev="$sha:$(pin "$dep" path)"
  test "$(git -C "$repo" rev-parse "$rev")" = "$(pin "$dep" object)"
  echo "$dep $sha"
  if [[ "$dep" = HostPrice ]]; then
    git -C "$repo" archive "$rev" | tar -xC "$tmp/58"
  else
    git -C "$repo" show "$rev" > "$tmp/build/$dep.lean"
  fi
done
if [[ "$#" = 2 && "$2" = --audit58 ]]; then
  bash "$tmp/58/check-lean.sh" "$math" > "$tmp/report58"
  diff -u "$tmp/58/Lean.txt" "$tmp/report58"
  echo 'Independent Audit58 matched Lean.txt' >&2
elif [[ "$#" != 1 ]]; then
  echo 'Usage: bash replay.sh MATHLIB [--audit58]' >&2
  exit 2
fi

cp "$tmp/58/"*.lean "$src/"*.lean "$tmp/build/"
cd "$tmp/build"
export LEAN_PATH="$PWD:$paths"
imports=(
  PriceIndex CubeBase CubeConnect CubeDiameterUnion CubeDiameter CubeGeometry
  CubeHomes CubeMajority CubeDesign GroupBase GroupDamage GroupProfile GroupLower
  OuterBase OuterCap CubeSupport GroupPair GroupChoice StarGraph StarTrace BareModel
  SidePrice ExtensionGraph ActualPrice RootWalk HostCap LayerResponse SelectorData
  Pentagons SenderCentre Signing SignalLinks HostData HostPrice Leaves73 R6Contracts
)
localmods=(SwitchInput74 SwitchBase74 SwitchBare74 SwitchCap74 SwitchCovers74
  SwitchSelector74 SwitchMap74 LayerKit74 SwitchContract74 Switches74 Audit74)
diff -u <(printf '%s.lean\n' "${localmods[@]}" | sort) <(printf '%s\n' *74.lean | sort)
sha256sum Leaves73.lean R6Contracts.lean *74.lean
for mod in "${imports[@]}" "${localmods[@]}"; do
  echo "checking $mod"
  timeout 240 "$bin/lean" -j2 -DwarningAsError=true -o "$mod.olean" "$mod.lean" | tee "$mod.out"
done
python3 -B - <<'PY'
import re
from pathlib import Path
public = []
for file in sorted(Path().glob("*74.lean")):
    stack = []
    for line in file.read_text(encoding="utf-8").splitlines():
        if line.startswith("namespace "):
            stack.append(line.split()[1])
        if re.match(r"^(noncomputable )?section\b", line):
            stack.append("")
        if re.match(r"^end\b", line):
            stack.pop()
        if line.startswith("theorem "):
            public.append(".".join([s for s in stack if s] + [line.split()[1]]))
    if stack:
        raise SystemExit("unclosed namespace in " + str(file))
audit = Path("Audit74.lean").read_text(encoding="utf-8")
names = re.findall(r"^#print axioms (\S+)$", audit, re.M)
checks = re.findall(r"^#check (\S+)$", audit, re.M)
if not public or set(public) - set(names) or names != checks or len(set(names)) != len(names):
    raise SystemExit("incomplete public statement coverage")
allowed = {"propext", "Classical.choice", "Quot.sound"}
seen = []
for line in Path("Audit74.out").read_text(encoding="utf-8").splitlines():
    if not line.startswith("'"):
        continue
    m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)", line)
    if not m or (m[2] and not set(m[2].split(", ")) <= allowed):
        raise SystemExit("unexpected axiom report " + line)
    seen.append(m[1])
if seen != names:
    raise SystemExit("missing or out-of-order axiom reports")
print(len(public), "public theorems covered,", len(names), "axiom reports checked")
PY
for mod in "${localmods[@]}"; do
  timeout 300 "$bin/leanchecker" -v "$mod"
done
timeout 1200 "$bin/leanchecker" -v --fresh Audit74
echo "kernel replay passed"
