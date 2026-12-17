#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export tmp=$(realpath "$1")
export LC_ALL=C
g++ -std=c++17 -O3 -march=native -DNINE7 corner8.cpp -o "$tmp/pair"
split -n l/24 "$tmp/scr" "$tmp/ch"
printf '%s\n' "$tmp"/ch?? | xargs -P "${JOBS:-8}" -n1 bash -ec '"$tmp/pair" "$tmp/corner" 5000 <"$0" >"$0.pass" 2>"$0.log"'
cat "$tmp"/ch??.pass >"$tmp/pass"
awk '{for(i=1;i<=5;i++)s[i]+=$i}END{print NR,s[1],s[2],s[3],s[4],s[5]}' "$tmp"/ch??.log
