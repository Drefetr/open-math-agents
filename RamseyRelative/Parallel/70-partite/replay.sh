#!/usr/bin/env bash
# Run from an isolated checkout with the pinned 58 commit available locally.
set -euo pipefail
export LC_ALL=C LEAN_NUM_THREADS=2
unset LEAN_PATH
src=$(cd "$(dirname "$0")" && pwd)
repo=$(git -C "$src" rev-parse --show-toplevel)
math=$(cd "${1:?usage: bash replay.sh MATHLIB [--with-58]}" && pwd)
[[ $# == 1 || ( $# == 2 && $2 == --with-58 ) ]]
pin=0df444a360eaa60ab8c11dca51a86af692955474
audit=d387151802181d2f64e2ba4bb207ea3619ef379e
test "$(git -C "$math" rev-parse HEAD)" = "$pin"
git -C "$math" diff --exit-code HEAD --
bin=$(cd "$math" && lean --print-prefix)/bin
"$bin/lean" --version | grep -F 'version 4.33.1,' | grep -F '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
echo "mathlib $pin"
echo "58-audit $audit"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp/58" "$tmp/check"
git -C "$repo" archive "$audit:RamseyRelative/Parallel/58-audit" | tar -xf - -C "$tmp/58"
if [[ ${2-} == --with-58 ]]; then
  bash "$tmp/58/check-lean.sh" "$math" | tee "$tmp/run58.txt"
  diff -u "$tmp/58/Lean.txt" "$tmp/run58.txt"
fi
paths=$(cd "$math" && lake env printenv LEAN_PATH)
cd "$tmp/check"
export LEAN_PATH="$PWD:$paths"
deps=(PriceIndex GroupBase RootWalk GroupDamage SenderCentre LayerResponse ExtensionGraph
      GroupProfile OuterBase OuterCap HostCap Signing Pentagons SignalLinks SelectorData HostData)
for mod in "${deps[@]}"; do
  cp "$tmp/58/$mod.lean" .
done
cp "$src/Partite70.lean" "$src/Audit70.lean" .
sha256sum Partite70.lean Audit70.lean
for mod in "${deps[@]}" Partite70 Audit70; do
  echo "checking $mod"
  timeout 180 "$bin/lean" -j2 -DwarningAsError=true -o "$mod.olean" "$mod.lean" | tee "$mod.out"
done
python3 -B - <<'PY'
from pathlib import Path
import re
public = ["Price58.R6." + name for name in re.findall(
    r"^theorem (\w+)", Path("Partite70.lean").read_text(), re.M)]
audit = Path("Audit70.lean").read_text().splitlines()
for command in ["#check ", "#print axioms "]:
    if not public or [s[len(command):] for s in audit if s.startswith(command)] != public:
        raise SystemExit("unexpected audit list for " + command)
allowed = {"propext", "Classical.choice", "Quot.sound"}
seen = []
for line in Path("Audit70.out").read_text().splitlines():
    if "depends on axioms" in line:
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]*)\]", line)
        if not match or not set(match[2].split(", ")) <= allowed:
            raise SystemExit("unexpected axiom report " + line)
        seen.append(match[1])
if seen != public:
    raise SystemExit("incomplete axiom report")
print(len(seen), "axiom reports checked")
PY
for mod in Partite70 Audit70; do
  timeout 180 "$bin/leanchecker" -v "$mod"
done
timeout 900 "$bin/leanchecker" -v --fresh Audit70
echo "kernel replay passed"
