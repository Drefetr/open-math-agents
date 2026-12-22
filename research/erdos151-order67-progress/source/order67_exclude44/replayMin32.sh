#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
PYTHONPATH=../order67_exchange45 python3 -B rootsMin.py >"$t/bases"
test "$(grep -c '^5 ' "$t/bases")" = 14
for p in genMin canon13 pack13 checkPack13;do
 g++ -std=c++17 -O3 -march=native "$p.cpp" -o "$t/$p"
done
grep '^5 ' "$t/bases" |"$t/genMin" "$t/bases" 32 32 0 1 2>"$t/count" |
 "$t/canon13" |sort -u >"$t/census"
test "$(cat "$t/count")" = '32 5969121 4494021 2729'
"$t/pack13" "$t/witness" <"$t/census" >"$t/packed"
"$t/checkPack13" "$t/witness" <"$t/census" >"$t/checked"
cmp "$t/checked" "$t/packed"
test ! -s "$t/checked"
(cd "$t"; sha256sum -c - <<'HASH'
3707aa6fee143be44a859add205f1e1cdf4f067c8fd3b5220b36ff70935225ad  census
6c1c9d19166e35d9428963bc4bb11f12e97e02b7511bd1615fab954d2138816d  witness
HASH
)
