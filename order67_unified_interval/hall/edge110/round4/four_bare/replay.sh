#!/usr/bin/env bash
# Run with Bash, GNU C++17, Python >=3.10 and assertions enabled.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
tmp=$(mktemp -d "$PWD/.check.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
export TMPDIR="$tmp"
root=../../../..
cxx=( "${CXX:-g++}" -O3 -std=c++17 )
if [[ "${POPCNT:-0}" == 1 ]]; then cxx+=(-mpopcnt); fi

python3 -B Shapes.py > "$tmp/shapes"
diff -u Shapes.csv "$tmp/shapes"
python3 -B Mixed.py
if [[ "${1:-}" == deficient ]]; then
    python3 -B Pure.py --deficient
    python3 -B - <<'PY'
from Cuts import slots
assert [slots(1,j,int(j==5),int(j==6),0) for j in (5,6)]==[1422,1494]
print('deficient mixed charges 1422 1494 budget 1248')
PY
    exit 0
fi
python3 -B Pure.py
python3 -B Cuts.py > "$tmp/cuts"
diff -u Cuts.csv "$tmp/cuts"
if [[ "${1:-}" == quick ]]; then exit 0; fi
if [[ "${1:-}" == audit ]]; then
    # Replay the historical three-bare test with the corrected pair bound.
    python3 -B - "$root/inactive_recurrence/round3/RestoreExtra.cpp" > "$tmp/corrected.cpp" <<'PY'
import sys
from pathlib import Path
s = Path(sys.argv[1]).read_text()
old = '(k3?0:k2-1)*groups[2][j].cost<=left-a.cost'
new = '(k3 || (k2-1)*a.cost+groups[2][j].cost<=left)'
assert s.count(old)+s.count(new)==1
print(s.replace(old,new),end='')
PY
    "${cxx[@]}" "$tmp/corrected.cpp" -o "$tmp/corrected"
    "$tmp/corrected" | diff -u Corrected.txt -
    "${cxx[@]}" Six.cpp -o "$tmp/six"
    "$tmp/six"
    exit 0
fi
"${cxx[@]}" Restore.cpp -o "$tmp/restore"
# Optional split replay on a multicore host. Concatenate in shape order.
if [[ "${SPLIT:-0}" == 1 ]]; then
    "$tmp/restore" 0 7 > "$tmp/a" & p1=$!
    "$tmp/restore" 8 8 > "$tmp/b" & p2=$!
    "$tmp/restore" 9 11 > "$tmp/c" & p3=$!
    "$tmp/restore" 12 14 > "$tmp/d" & p4=$!
    wait "$p1"; wait "$p2"; wait "$p3"; wait "$p4"
    cat "$tmp"/{a,b,c,d} | diff -u Restore.txt -
else
    "$tmp/restore" | diff -u Restore.txt -
fi
echo "All four-bare checks passed."
