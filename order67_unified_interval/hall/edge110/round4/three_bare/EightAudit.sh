#!/usr/bin/env bash
# Recheck the three historical searches with the corrected suffix cost bound.
set -euo pipefail
cd "$(dirname "$0")"
D=../../../../inactive_recurrence/round3
tmp="$(mktemp -d "$PWD/EightTemp.XXXXXXXX")"
trap 'rm -rf "$tmp"' EXIT
export TMPDIR="$tmp"
for f in Restore67 Bare7 RestoreExtra; do
    sed -e 's/(left - 1) \* pairs\[j\].cost/(left - 2) * a.cost + pairs[j].cost/' \
        -e 's/(k3?0:k2-1)\*groups\[2\]\[j\].cost/(k3?0:(k2-2)*a.cost+groups[2][j].cost)/' \
        "$D/$f.cpp" > "$tmp/$f.cpp"
    g++ -I"$D" -O3 -std=c++17 "$tmp/$f.cpp" -o "$tmp/$f"
    "$tmp/$f"
done
