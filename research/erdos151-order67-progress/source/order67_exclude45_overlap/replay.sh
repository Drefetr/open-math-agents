#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export GENG=${GENG:-geng}
TMPDIR45=$(mktemp -d)
export TMPDIR45
trap 'rm -rf "$TMPDIR45"' EXIT
sed '/^int main(/,$d' "${PREV:-../order67_exclude46}/core_check.cpp" > "$TMPDIR45/orientation.hpp"
g++ -std=c++17 -O3 -march=native -I"$TMPDIR45" overlap.cpp -o "$TMPDIR45/check"
seq 0 15 | xargs -P "${JOBS:-6}" -n1 bash -c '
set -eo pipefail
"$GENG" -q -k 11 "$1/16" | "$TMPDIR45/check" > "$TMPDIR45/r$1" 2> "$TMPDIR45/s$1"
' _
cat "$TMPDIR45"/r* | sort -n
awk '{n+=$1; k+=$2; r+=$3} END{print n,k,r;exit(n!=138892304 || k!=31566004 || r!=0)}' "$TMPDIR45"/s*
