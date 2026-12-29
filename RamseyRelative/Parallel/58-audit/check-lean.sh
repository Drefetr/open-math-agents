#!/bin/bash
# Pass the absolute or relative path to the prepared mathlib checkout.
set -euo pipefail
export LC_ALL=C
export LEAN_NUM_THREADS=2
src=$(cd "$(dirname "$0")" && pwd)
math=$(cd "${1:?usage: bash check-lean.sh MATHLIB}" && pwd)
pin=0df444a360eaa60ab8c11dca51a86af692955474
test "$(git -C "$math" rev-parse HEAD)" = "$pin"
git -C "$math" diff --exit-code HEAD --
unset LEAN_PATH
paths=$(cd "$math" && lake env printenv LEAN_PATH)
bin=$(cd "$math" && lean --print-prefix)/bin
"$bin/lean" --version | grep 'version 4.33.1,'
echo "mathlib $pin"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp "$src"/*.lean "$tmp/"
cd "$tmp"
export LEAN_PATH="$PWD:$paths"
modules=(
  PriceIndex CubeBase CubeConnect CubeDiameterUnion CubeDiameter CubeGeometry
  CubeHomes CubeMajority CubeDesign GroupBase GroupDamage GroupProfile GroupLower
  OuterBase OuterCap CubeSupport GroupPair GroupChoice StarGraph StarTrace BareModel
  SidePrice ExtensionGraph ActualPrice RootWalk HostCap LayerResponse SelectorData
  Pentagons SenderCentre Signing SignalLinks HostData HostPrice Audit58
)
diff -u <(printf '%s.lean\n' "${modules[@]}" | sort) <(printf '%s\n' *.lean | sort)
for mod in "${modules[@]}"; do
  echo "checking $mod"
  timeout 180 "$bin/lean" -j2 -DwarningAsError=true -o "$mod.olean" "$mod.lean" | tee "$mod.out"
done
# Match the whole list of printed dependencies, including order of checks.
python3 -B - <<'PY'
from pathlib import Path
import re
expected = [line.split()[-1] for line in Path("Audit58.lean").read_text().splitlines()
            if line.startswith("#print axioms ")]
allowed = {"propext", "Classical.choice", "Quot.sound"}
seen = []
for line in Path("Audit58.out").read_text().splitlines():
    match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]*)\]", line)
    if match is None or not set(match[2].split(", ")) <= allowed:
        raise SystemExit("unexpected axiom report " + line)
    seen.append(match[1])
if not expected or seen != expected:
    raise SystemExit("incomplete axiom report")
print(len(seen), "axiom reports checked")
PY
timeout 900 "$bin/leanchecker" -v --fresh Audit58
echo "kernel replay passed"
