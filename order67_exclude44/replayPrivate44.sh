#!/usr/bin/env bash
# Recheck the historical private-group table entries used at 44 and 45 highs.
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C OMP_NUM_THREADS="${JOBS:-4}"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
g++ -O3 -std=c++17 privateBases.cpp -o "$t/bases"
"$t/bases" | python3 -B matchPrivate44.py
(
 cd prior/order67_forty_six_exclude94
 python3 -B Order67PrivateGroups.py | cmp prior-results.txt -
 echo 'Single-group checks passed'
 g++ -std=c++17 -O3 -fopenmp JointGroups.cpp -o "$t/joint"
 "$t/joint" | cmp results.txt -
 echo 'Joint-group checks passed'
)
(
 cd prior/order67_forty_six_exclude93
 g++ -std=c++17 -O3 -fopenmp ContactBound.cpp -o "$t/contact"
 "$t/contact" | sort -nk1,1 -nk2,2 | cmp results.txt -
 echo 'Contact checks passed'
)
