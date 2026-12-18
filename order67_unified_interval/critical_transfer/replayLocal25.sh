#!/usr/bin/env bash
# Independent local checks for J, eleven positions and the 106-edge case.
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
sha256sum -c inputs.sha256
for p in patterns auditJ audit106 eleven; do
    g++ -std=c++17 -O3 "$p.cpp" -o "$d/$p"
done
"$d/patterns" "$d/all" "$d/bins"
echo "cd822459b7ad52681a5c6a714543ac161ad2f6717d2d36f891b1fb90e9a734c6  $d/all" | sha256sum -c -
python3 -B checkJ.py "$d/all"
"$d/auditJ" "$d/all"
python3 -B check106.py "$d/all"
"$d/audit106" "$d/all"
python3 -B elevenHeads.py ../../order67_exclude45/residual11_exc.txt "$d/demands"
"$d/eleven" "$d/demands"
