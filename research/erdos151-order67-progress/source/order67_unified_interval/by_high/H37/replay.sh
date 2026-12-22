#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
if [[ -z "${LINKS:-}" ]]; then
    tmp=$(mktemp -d)
    trap 'rm -rf "$tmp"' EXIT
    t=../../../order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30
    sed 's/n<=10/n<=12/' "$t/TenLinks.cpp" > "$tmp/all.cpp"
    g++ -std=c++17 -O3 -I"$t" "$tmp/all.cpp" -o "$tmp/all"
    python3 -B ../../critical_transfer/round3/Seeds.py "$tmp/seeds"
    "$tmp/all" > "$tmp/catalogue"
    LINKS=$tmp
fi
LINKS=$(realpath "$LINKS")
bash Replay28.sh "$LINKS"
bash Replay29.sh "$LINKS"
python3 -B - "$LINKS/seeds" <<'PYTHON'
import sys
with open(sys.argv[1]) as f:
    rows=[list(map(int,x.split())) for x in f]
assert len(rows)==6591
minimum={}
for v in rows:
    d=v[0]
    heavy,mandatory=v[d+1],v[d+3]
    assert d in (8,9) and mandatory & ~heavy == 0
    minimum[d]=min(minimum.get(d,99),heavy.bit_count()+mandatory.bit_count())
assert minimum=={8:4,9:1}
print("Critical neighbour excess lower bounds",minimum)
PYTHON
(
    td=$(mktemp -d)
    trap 'rm -rf "$td"' EXIT
    cd ../H36
    python3 -B Caps.py
    python3 -B Check20.py "$LINKS/seeds"
    g++ -std=c++17 -O3 -march=native -DORDER=29 Star.cpp -o "$td/check"
    "$td/check" "$LINKS/seeds" "$LINKS/catalogue"
)
python3 -B Floor30.py "$LINKS/seeds"
python3 -B Replay.py "$@"
