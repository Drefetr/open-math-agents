#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
dir=$PWD
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
if [[ ${1:-} == --short ]];then
  cp candidates8.txt "$t/pass"
  g++ -O3 -std=c++17 -march=native corner8.cpp -o "$t/pair"
  g++ -O3 -std=c++17 -march=native orient36.cpp -o "$t/orient"
else
  bash gen36.sh "$t" 8
  mv "$t/8/all" "$t/all"
  bash screen8.sh "$t"
  (cd "$t"; sha256sum -c "$dir/generation8.sha256")
fi
python3 -B corner8.py >"$t/corner"
if [[ ${1:-} != --short ]];then
  bash corners8.sh "$t"
  cmp candidates8.txt "$t/pass"
fi
"$t/pair" "$t/corner" 250000 <"$t/pass" >"$t/deep"
"$t/orient" 1 1000000 <"$t/deep" >"$t/last"
python3 -B denseTable.py "$t/dtable.top" 36 >"$t/dtable"
python3 -B transferTable.py >"$t/table"
python3 -B ownerInc.py >"$t/ow"
python3 -B tied37.py | cmp tied37.txt -
bash reduce8.sh "$t"
cmp last8.txt "$t/strong"
python3 -B incidence.py <"$t/strong" >"$t/inc"
"$t/cross" "$t/dtable" "$t/table" 100000 0 "$t/ow" "$t/inc" <"$t/strong" >"$t/end"
test ! -s "$t/end"
(cd "$t"; sha256sum -c "$dir/proof8.sha256")
