#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [[ $# == 0 ]]; then
    t=../../../order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30
    sed 's/n<=10/n<=12/' "$t/TenLinks.cpp" > "$tmp/all.cpp"
    g++ -std=c++17 -O3 -I"$t" "$tmp/all.cpp" -o "$tmp/all"
    python3 -B ../../critical_transfer/round3/Seeds.py "$tmp/seeds"
    "$tmp/all" > "$tmp/catalogue"
    rows=$tmp
else
    rows=$1
fi
echo "8e6bafd71376af18acdd2c91489f27a5ee7227054081c1977a6b2ceb8c7e7d5a  $rows/seeds" | sha256sum -c -
echo "e4a25aab130ba8121227b15d9bbd20daad471bba24c79b163735a4bb4afc327c  $rows/catalogue" | sha256sum -c -
python3 - <<'PYTHON'
from itertools import combinations_with_replacement
import sys
sys.path.insert(0, '../../critical_transfer/round5')
from Exterior import ceiling, ZMAX
for d in range(8,14):
    maximum=-1
    for D in combinations_with_replacement(range(8,14),d):
        s=sum(D)-8*d
        floor=min(max(q,2*q-ceiling(d,z,D,True)) for z in range(ZMAX[d]+1) for q in [38-z])
        if 5*d-s<floor:continue
        maximum=max(s,maximum)
        if d==11:assert s+sum(max(0,p-10) for p in D)<=20
    assert maximum==[19,19,18,18,10,2][d-8]
    print('degree',d,'neighbour weight cap',maximum)
PYTHON
g++ -std=c++17 -march=native -O3 Small29.cpp -o "$tmp/small"
g++ -std=c++17 -march=native -O3 Fast29.cpp -o "$tmp/check"
"$tmp/check" 126 Price29.txt large < "$rows/catalogue" &
pid=$!
for degree in 8 9;do
    "$tmp/small" 126 "$degree" < "$rows/seeds"
done | "$tmp/check" 126 Price29.txt
wait "$pid"
