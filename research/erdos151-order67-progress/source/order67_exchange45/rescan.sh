#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d "$PWD/rescan.XXXXXXXX")
echo "Scan directory $out"
export out GENG=${GENG:-geng}
g++ -std=c++17 -O3 -march=native exchange.cpp -o "$out/exchange"
cd ../order67_exclude45
g++ -std=c++17 -O3 -march=native scan.cpp -o "$out/scan"
seq 0 15 | xargs -P "${JOBS:-6}" -n1 bash -c '
set -eo pipefail
"$GENG" -k -D9 -d3 12 22:37 "$1/16" 2>"$out/g$1" |
    "$out/scan" 12 x 0 > "$out/r$1" 2>"$out/s$1"
' _
awk '{for(i=1;i<=6;i++)a[i]+=$i}END{for(i=1;i<=6;i++)print a[i];exit(a[1]!=5201521089)}' "$out"/s[0-9]*
cat "$out"/r[0-9]* > "$out/retained.txt"
if [[ -s "$out/retained.txt" ]]; then
    python3 -B -c 'from make_extensions import graph6_from_code;import sys
for line in sys.stdin:print(graph6_from_code(12,int(line.split()[0])))' < "$out/retained.txt" > "$out/rest.g6"
    "$out/exchange" nine < "$out/rest.g6" > "$out/unresolved.txt"
fi
