#!/usr/bin/env bash
set -euo pipefail
p=$(cd "$1" && pwd)
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
export LEAN_PATH="$PWD" ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
lean --version
cp "$p/../DegreeThree/Candidates.lean" "$p/../Components/Capacity.lean" \
  "$p/11-lean"/{Capacity.patch,FiniteCount.lean,SevenSites.lean,Obstruction.lean} \
  "$p/23-lean/Rank.lean" "$p/47-lean/Assembly.lean" "$here/Four.lean" .
sha256sum --check --strict "$p/47-lean/Inputs.sha256"
patch --batch --fuzz=0 Capacity.lean < Capacity.patch
for mod in Candidates Capacity FiniteCount SevenSites Obstruction Rank Assembly Four; do
  timeout 90s lean -j2 -o "$mod.olean" "$mod.lean"
done
"$(lean --print-prefix)/bin/leanchecker" -v Four
echo "PASS Four"
