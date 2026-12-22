#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export t=$(realpath "$1")
export LC_ALL=C k=$2
split -n l/12 "$t/pre$k" "$t/r$k"
printf '%s\n' "$t"/r"$k"??|xargs -P "${JOBS:-8}" -n1 bash -ec '"$t/cross$k" "$t/dtable" "$t/table" 100000 0 "$t/ow" <"$0" >"$0.strong" 2>"$0.log"'
cat "$t"/r"$k"??.strong >"$t/strong$k"
awk '{a+=$1;b+=$2}END{print NR,a,b}' "$t"/r"$k"??.log
