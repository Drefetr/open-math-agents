#!/usr/bin/env bash
set -euo pipefail
export PYTHONHASHSEED=0 LC_ALL=C PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
par=$(realpath "$1")
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
run() (
    i=$1
    cd "$par"/"$i"-*/
    echo "-- $i --"
    py() { python3 -B "$@"; }
    cpp() { g++ -O3 -march=native -Wall -Wextra "$1.cpp" -o "$tmp/$1" "${@:2}"; "$tmp/$1"; }
    case "$i" in
        102) py check.py "$par/84-rows/kolodyazhny52.g6"; py crossing.py; cpp Seeds -std=c++20 -Werror -pedantic ;;
        106) bash replay.sh ;;
        109) py control.py "$par/93-twostep/Shared93.lean" ;;
        110) py control.py ;;
        *) py check.py ;;
    esac
    case "$i" in
        96) py pentagons.py ;;
        100) py upper.py; py pairs.py ;;
        101) py example.py; py balanced.py ;;
        103) py wheel_check.py; py pairs_check.py ;;
        104) py thirteen.py; cpp large -std=c++17 -fsanitize=bounds,shift,builtin -fno-sanitize-recover=all ;;
        105) cpp cover -std=c++17 -Werror; cpp gaps -std=c++17 -Werror ;;
        107) cpp audit66 -std=c++20 <kolodyazhny66.g6 ;;
        108) py ceiling.py; py endpoints.py ;;
    esac
    echo "PASS $i"
)
if (( $# == 2 )); then run "$2"; else for i in {95..110}; do run "$i"; done; fi
