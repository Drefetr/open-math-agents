#!/usr/bin/env bash
# Two independent supplements. Neither is needed by replay25.sh.
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
sha256sum -c inputs.sha256
g++ -std=c++17 -O3 embeddedCut.cpp -o "$d/cut"
"$d/cut" < links19.txt > "$d/cut.out"
python3 -B embeddedCut.py "$d/cut.out"

# Change only scratch copies. Omit the P3 test both in generating
# the input and in the two checks of the resulting larger catalogue.
python3 - "$d" <<'PY'
from pathlib import Path
import sys
d=Path(sys.argv[1])
s=Path('patterns.cpp').read_text()
a=s.index('        // A monochromatic P3')
b=s.index('        // Retain the same deletions',a)
(d/'patterns.cpp').write_text(s[:a]+s[b:])
for name,test,repl in [
    ('Cascade','if(pc(x)==3)top=min(top,cache[z].path);',''),
    ('Audit25','limit[z][size_of(x)==3]','limit[z][0]')]:
    s=Path(name+'.cpp').read_text()
    assert s.count(test)==1 and s.count('163443')==1
    (d/(name+'.cpp')).write_text(s.replace(test,repl).replace('163443','212701'))
PY
for prog in patterns Cascade Audit25; do
    g++ -std=c++17 -O3 "$d/$prog.cpp" -o "$d/$prog"
done
"$d/patterns" "$d/all" "$d/bins"
for prog in Cascade Audit25; do
    "$d/$prog" "$d/all" | tee "$d/$prog.txt"
    cmp "$d/$prog.txt" Larger.txt
done
