#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t=$(realpath "$1")
g++ -O3 -std=c++17 -march=native balance36.cpp -o "$t/bal"
python3 -B capacity36.py >"$t/profiles"
echo 'max_degree,profile_index,basic,degree_seven,all_degrees,owner_capacity,compatible_links' >"$t/balance36.csv"
for d in 6 7 8;do
  "$t/bal" "$t/profiles" "$t/dtable" <"$t/$d/all" >"$t/$d/balance"
  cat "$t/$d/balance" >>"$t/balance36.csv"
done
