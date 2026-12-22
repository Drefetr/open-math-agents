#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$1" && pwd)
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 Spokes.py "$root"
g++ -std=c++17 -O3 -march=native Profiles.cpp -o "$tmp/profiles"
"$tmp/profiles" > "$tmp/leaves"
grep -q '^bare 0 size 8 classes 75 ' "$tmp/leaves"
grep -q '^bare 1 size 8 classes 1348 ' "$tmp/leaves"
python3 Cross.py < "$tmp/leaves"
g++ -std=c++17 -O3 Weights.cpp -o "$tmp/weights"
"$tmp/weights" 2 100 > "$tmp/projection"
grep '^H ' "$tmp/projection" | sort > "$tmp/costs"
diff -u - "$tmp/costs" <<'LIMIT'
H 100 0 0 26 16 0
H 100 0 1 24 17 0
H 100 0 2 22 18 0
LIMIT
python3 Impact.py "$root/integration/round3/v3/Hist42.csv.gz"
