#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export t=$(realpath "$1")
export LC_ALL=C k=$2
g++ -std=c++17 -O3 -march=native -DFAMILY38 -DFAMILY36 -DTRIPLE36="$k" profileTriple.cpp -o "$t/p$k"
split -n l/48 "$t/marks" "$t/z$k"
printf '%s\n' "$t"/z"$k"?? | xargs -P "${JOBS:-8}" -n1 bash -ec '"$t/p$k" "$t/dtable" <"$0" >"$0.profiles"'
cat "$t"/z"$k"??.profiles >"$t/profiles$k"
grep -c 1 "$t/profiles$k"
