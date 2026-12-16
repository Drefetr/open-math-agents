#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export out=${OUT:-run9}
mkdir -p obj
g++ -O3 -std=c++17 -march=native swapfast.cpp -o obj/current
for d in 6 7; do
  seq 0 127|xargs -P "${WORKERS:-2}" -n1 bash -c '
    set -eo pipefail
    p=$out/$1/$2
    while ! test -s "$p.done"; do sleep 3; done
    if ! test -f "$p.final"; then
      obj/current < "$p.g6" > "$p.part" 2>"$p.stat2"
      test "$(cut -d" " -f4 "$p.done")" = "$(cut -d" " -f1 "$p.stat2")"
      mv "$p.part" "$p.final"
    fi
  ' _ "$d"
  cat "$out/$d/"*.final >"obj/final$d"
  wc -l "obj/final$d"
done
