#!/usr/bin/env bash
set -euo pipefail
geng=${GENG:-geng}
mkdir -p run
g++ -std=c++17 -O3 -march=native core_check.cpp -o core_check
export geng
scan_class(){
  set -euo pipefail
  local n=$1 i=$2
  "$geng" -k "$n" "$i/16" 2>"run/g$n-$i" | ./core_check "$n" >"run/r$n-$i" 2>"run/s$n-$i"
}
export -f scan_class
for n in 10 11; do
  seq 0 15 | xargs -P "${JOBS:-4}" -n 1 bash -c 'scan_class "$@"' _ "$n"
  sort -n run/r"$n"-* > "residual$n.txt"
  awk '{for(i=1;i<=5;i++) a[i]+=$i} END{print a[1],a[2],a[3],a[4],a[5]}' run/s"$n"-* > "summary$n.txt"
  cat "summary$n.txt"
done
