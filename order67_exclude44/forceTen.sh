#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export t=$(realpath "$1")
export LC_ALL=C
g++ -std=c++17 -march=native -O3 forceTen.cpp -o "$t/force"
split -n l/48 "$t/scr" "$t/job"
printf '%s\n' "$t"/job?? | xargs -P "${JOBS:-8}" -n1 bash -ec '"$t/force" "$t/corner" 6000 <"$0" >"$0.out"'
cat "$t"/job??.out >"$t/marks"
wc -l "$t/marks"
