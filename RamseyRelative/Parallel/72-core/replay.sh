#!/usr/bin/env bash
# Run in the fork with the commits below fetched. No existing project oleans are used.
set -euo pipefail
export LC_ALL=C LEAN_NUM_THREADS=2
unset LEAN_PATH
src=$(cd "$(dirname "$0")" && pwd)
repo=$(git -C "$src" rev-parse --show-toplevel)
math=$(cd "${1:?usage: bash replay.sh MATHLIB [--with-58]}" && pwd)
[[ $# == 1 || ( $# == 2 && $2 == --with-58 ) ]]
pin=0df444a360eaa60ab8c11dca51a86af692955474
audit=d387151802181d2f64e2ba4bb207ea3619ef379e
partite=b04a3f7678a0f04d8a0deef312ff1a55879a50b0
negative=49b208726eb91ff66de7c16195fd9685207c13e0
contract=44291322ce6f39f10d31a222cea50eaa291fb119
test "$(git -C "$math" rev-parse HEAD)" = "$pin"
git -C "$math" diff --exit-code HEAD --
bin=$(cd "$math" && lean --print-prefix)/bin
"$bin/lean" --version | grep -F 'version 4.33.1,' | grep -F '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
printf '%s\n' "mathlib $pin" "58-audit $audit" "70-partite $partite" "71-negative $negative" "76-assembly $contract"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp/58" "$tmp/check"
p=RamseyRelative/Parallel
git -C "$repo" archive "$audit:$p/58-audit" | tar -xf - -C "$tmp/58"
if [[ ${2-} == --with-58 ]]; then
  bash "$tmp/58/check-lean.sh" "$math" > "$tmp/run58.txt"
  diff -u "$tmp/58/Lean.txt" "$tmp/run58.txt"
  echo "Audit58 transcript matched" >&2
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
for mod in "${deps[@]}"; do cp "$tmp/58/$mod.lean" .; done
git -C "$repo" show "$partite:$p/70-partite/Partite70.lean" > Partite70.lean
git -C "$repo" show "$negative:$p/71-negative/Negative71.lean" > Negative71.lean
git -C "$repo" show "$contract:$p/76-assembly/R6Contracts.lean" > R6Contracts.lean
ours=(Glue72 Chain72 Rim72 Transport72 Thin72 Core72 Audit72)
all=("${deps[@]}" Partite70 Negative71 R6Contracts "${ours[@]}")
cp "$src"/*.lean .
diff -u <(printf '%s.lean\n' "${all[@]}" | sort) <(printf '%s\n' *.lean | sort)
sha256sum Partite70.lean Negative71.lean R6Contracts.lean "${ours[@]/%/.lean}"
for mod in "${all[@]}"; do
  echo "checking $mod"
  timeout 240 "$bin/lean" -j2 -DwarningAsError=true -o "$mod.olean" "$mod.lean" | tee "$mod.out"
done
python3 -B - "${ours[@]}" <<'PY'
import re
import sys
from pathlib import Path
decls = []
for name in sys.argv[1:]:
    ns = []
    src = Path(name + ".lean").read_text()
    if re.search(r"\b(?:sorry|admit|axiom|native_decide)\b", src):
        raise SystemExit("prohibited token in " + name)
    for line in src.splitlines():
        if line.startswith("namespace "):
            ns.append(line[10:])
        if line.startswith("end ") and ns.pop() != line[4:]:
            raise SystemExit("unexpected namespace close in " + name)
        m = re.match(r"^(?:noncomputable )?(?:theorem|def|abbrev|structure) ([\w.]+)", line)
        if m:
            decls.append(".".join(ns + [m[1]]))
    if ns:
        raise SystemExit("unclosed namespace in " + name)
audit = Path("Audit72.lean").read_text().splitlines()
for cmd in ["#check ", "#print axioms "]:
    if not decls or [s[len(cmd):] for s in audit if s.startswith(cmd)] != decls:
        raise SystemExit("incomplete audit list for " + cmd)
seen = []
allowed = {"propext", "Classical.choice", "Quot.sound"}
for line in Path("Audit72.out").read_text().splitlines():
    if "axioms" not in line:
        continue
    m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])", line)
    if not m or (m[2] and not set(m[2].split(", ")) <= allowed):
        raise SystemExit("unexpected axiom report " + line)
    seen.append(m[1])
if seen != decls:
    raise SystemExit("axiom audit incomplete")
print(len(seen), "public declarations checked, including all public theorems")
PY
for mod in "${ours[@]}"; do
  timeout 240 "$bin/leanchecker" -v "$mod"
done
timeout 1200 "$bin/leanchecker" -v --fresh Audit72
echo "kernel replay passed"
