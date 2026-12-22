#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export GENG=${GENG:-geng}
export out=${OUT:-run9}
mkdir -p "$out"
g++ -O3 -march=native -std=c++17 rapid.cpp -o "$out/rapid"
python3 -B link9.py "$out/table"
for D in 5 6 7; do
  mkdir -p "$out/$D"
  if [[ $D == 5 ]]; then shards=16; else shards=128; fi
  export D shards
  seq 0 $((shards-1))|xargs -P "${JOBS:-8}" -n1 bash -c '
    set -eo pipefail
    p=$out/$D/$1
    if [[ -s $p.done && -f $p.g6 ]];then exit 0;fi
    "$GENG" -k -D"$D" -d3 12 "30:$((6*D))" "$1/$shards" 2>"$p.log" |
      "$out/rapid" "$D" "$out/table" >"$p.tmp" 2>"$p.stat"
    test "$(awk "/^>Z/{print \$2}" "$p.log")" = "$(cut -d" " -f1 "$p.stat")"
    mv "$p.tmp" "$p.g6"
    mv "$p.stat" "$p.done"
  ' _
  awk '{for(i=1;i<=4;i++)s[i]+=$i}END{print NR,s[1],s[2],s[3],s[4]}' "$out/$D/"*.done
done
