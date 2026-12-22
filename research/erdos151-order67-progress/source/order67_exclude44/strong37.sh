#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export tmp=$(realpath "$1")
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
for file in "$tmp"/start??;do
  if [[ ${2:-} == --live ]];then
    while ! test -s "$file.log";do sleep 2;done
  fi
  echo "$file"
done | xargs -P "${JOBS:-8}" -n1 bash -ec '"$tmp/cross" "$tmp/dtable" "$tmp/table" 100000 0 "$tmp/ow" <"$0.pass" >"$0.final" 2>"$0.sl"'
cat "$tmp"/start??.final >"$tmp/final"
awk '{s+=$1;t+=$2}END{print NR,s,t}' "$tmp"/start??.sl
