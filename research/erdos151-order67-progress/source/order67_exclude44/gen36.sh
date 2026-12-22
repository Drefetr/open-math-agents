#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(realpath "$1")
export tmp LC_ALL=C PYTHONDONTWRITEBYTECODE=1
for name in dense denseCanon;do g++ -std=c++17 -O3 -march=native "$name.cpp" -o "$tmp/$name";done
python3 -B denseLinks.py 36 >"$tmp/bases"
for d in ${2:-6 8 7};do
  mkdir -p "$tmp/$d"
  awk -v d="$d" -v dir="$tmp/$d" '$1==d{print >(dir"/in"++i)}' "$tmp/bases"
  n=$(grep -c "^$d " "$tmp/bases")
  export d
  seq 1 "$n" | xargs -P "${JOBS:-8}" -n1 bash -ec 'set -o pipefail; f="$tmp/$d"; "$tmp/dense" 36 <"$f/in$0" 2>"$f/log$0" |"$tmp/denseCanon" >"$f/rep$0"'
  awk '$1==36{a+=$2;b+=$3;c+=$4}END{print a,b,c}' "$tmp/$d"/log[0-9]*
  sort -u "$tmp/$d"/rep[0-9]* >"$tmp/$d/all"
  wc -l "$tmp/$d/all"
done
