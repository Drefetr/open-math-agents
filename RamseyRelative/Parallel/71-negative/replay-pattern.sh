#!/usr/bin/env bash
# Run in the 71 checkout with the 58, 70, 72 and 76 commit objects available.
set -euo pipefail
export LC_ALL=C LEAN_NUM_THREADS=2
unset LEAN_PATH
src=$(cd "$(dirname "$0")" && pwd)
repo=$(git -C "$src" rev-parse --show-toplevel)
math=$(cd "${1:?usage: bash replay-pattern.sh MATHLIB [--with-58]}" && pwd)
[[ $# == 1 || ( $# == 2 && $2 == --with-58 ) ]]
pin=0df444a360eaa60ab8c11dca51a86af692955474
audit=d387151802181d2f64e2ba4bb207ea3619ef379e
partite=b04a3f7678a0f04d8a0deef312ff1a55879a50b0
contracts=44291322ce6f39f10d31a222cea50eaa291fb119
previous=f6316f0b246e745db4b81f779dd14e3d88fc055f
core=2933f7856173d6a76df58a68269241bb071b285a
test "$(git -C "$math" rev-parse HEAD)" = "$pin"
git -C "$math" diff --exit-code HEAD --
bin=$(cd "$math" && lean --print-prefix)/bin
"$bin/lean" --version | grep -F 'version 4.33.1,' | grep -F '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
echo "mathlib $pin"
echo "58-audit $audit"
echo "70-partite $partite"
echo "71-negative $previous (Negative71 and Separated71)"
for mod in Negative71 Separated71; do
  git -C "$repo" show "$previous:RamseyRelative/Parallel/71-negative/$mod.lean" | cmp - "$src/$mod.lean"
done
echo "72-core $core"
echo "76-assembly $contracts"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp/58" "$tmp/70" "$tmp/76" "$tmp/72" "$tmp/check"
git -C "$repo" archive "$audit:RamseyRelative/Parallel/58-audit" | tar -xf - -C "$tmp/58"
git -C "$repo" archive "$partite:RamseyRelative/Parallel/70-partite" | tar -xf - -C "$tmp/70"
git -C "$repo" archive "$contracts:RamseyRelative/Parallel/76-assembly" | tar -xf - -C "$tmp/76"
git -C "$repo" archive "$core:RamseyRelative/Parallel/72-core" | tar -xf - -C "$tmp/72"
if [[ ${2-} == --with-58 ]]; then
  bash "$tmp/58/check-lean.sh" "$math" > "$tmp/run58.txt"
  diff -u "$tmp/58/Lean.txt" "$tmp/run58.txt"
  echo "Audit58 fresh replay matches the pinned transcript" >&2
fi
paths=$(cd "$math" && lake env printenv LEAN_PATH)
cd "$tmp/check"
export LEAN_PATH="$PWD:$paths"
deps=(
  PriceIndex CubeBase CubeConnect CubeDiameterUnion CubeDiameter CubeGeometry
  CubeHomes CubeMajority CubeDesign GroupBase GroupDamage GroupProfile GroupLower
  OuterBase OuterCap CubeSupport GroupPair GroupChoice StarGraph StarTrace BareModel
  SidePrice ExtensionGraph ActualPrice RootWalk HostCap LayerResponse SelectorData
  Pentagons SenderCentre Signing SignalLinks HostData HostPrice
)
for mod in "${deps[@]}"; do
  cp "$tmp/58/$mod.lean" .
done
cp "$tmp/70/Partite70.lean" "$tmp/76/R6Contracts.lean" .
coremods=(Glue72 Chain72 Rim72 Transport72 Thin72 Core72)
for mod in "${coremods[@]}"; do
  cp "$tmp/72/$mod.lean" .
done
cp "$src/Negative71.lean" "$src/Separated71.lean" "$src/Pattern71.lean" "$src/AuditPattern71.lean" .
mods=(Partite70 R6Contracts Negative71 "${coremods[@]}" Separated71 Pattern71 AuditPattern71)
sha256sum "${mods[@]/%/.lean}"
for mod in "${deps[@]}" "${mods[@]}"; do
  echo "checking $mod"
  timeout 240 "$bin/lean" -j2 -DwarningAsError=true -o "$mod.olean" "$mod.lean" | tee "$mod.out"
done
python3 -B - <<'PY'
from pathlib import Path
import re
names, scopes = [], []
source = Path("Pattern71.lean").read_text()
if re.search(r"\b(?:sorry|admit|axiom|native_decide)\b", source):
    raise SystemExit("unexpected proof token")
for line in source.splitlines():
    if line.startswith("namespace "):
        scopes.append(line.split()[1])
    if line.startswith("end ") and scopes.pop() != line.split()[1]:
        raise SystemExit("unexpected namespace close")
    if line.startswith(("structure ", "def ", "theorem ", "abbrev ")):
        names.append(".".join(scopes + [line.split()[1]]))
audit = Path("AuditPattern71.lean").read_text().splitlines()
for command in ["#check ", "#print axioms "]:
    if not names or scopes or [s[len(command):] for s in audit if s.startswith(command)] != names:
        raise SystemExit("unexpected audit list for " + command)
allowed = {"propext", "Classical.choice", "Quot.sound"}
seen = []
for line in Path("AuditPattern71.out").read_text().splitlines():
    if "axioms" in line:
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]*)\]", line)
        if not match or not set(match[2].split(", ")) <= allowed:
            raise SystemExit("unexpected axiom report " + line)
        seen.append(match[1])
if seen != names:
    raise SystemExit("incomplete axiom report")
print(len(seen), "axiom reports checked")
PY
for mod in "${mods[@]}"; do
  timeout 240 "$bin/leanchecker" -v "$mod"
done
timeout 1200 "$bin/leanchecker" -v --fresh AuditPattern71
echo "kernel replay passed"
