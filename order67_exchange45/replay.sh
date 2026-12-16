#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export tmp
export GENG=${GENG:-geng}
jobs=${JOBS:-6}
g++ -O3 -std=c++17 -march=native exchange.cpp -o "$tmp/check"
python3 -B inputs.py "$tmp"
if [[ ${1:-} != --reuse-eleven ]]; then
  seq 0 15 | xargs -P "$jobs" -n1 bash -c '
  set -eo pipefail
  "$GENG" -q -k 11 "$1/16" | "$tmp/check" census >"$tmp/c$1" 2>"$tmp/l$1"
  ' _
  awk '{n+=$1}END{print "Census",n;exit(n!=138892304)}' "$tmp"/l[0-9]*
  cat "$tmp"/c[0-9]* | sort >"$tmp/actual"
  awk '{print $2}' ../order67_exclude45/residual11_exc.txt | sort >"$tmp/expected"
  cmp "$tmp/actual" "$tmp/expected"
fi
"$tmp/check" nine < "$tmp/four"
"$tmp/check" ten < "$tmp/eleven" > "$tmp/r10"
cmp "$tmp/r10" residual10pivot.txt
"$tmp/check" bounds < "$tmp/ten" > "$tmp/bounds"
cmp "$tmp/bounds" bounds.txt
python3 reduce.py
split -n l/8 "$tmp/ext" "$tmp/batch"
printf '%s\n' "$tmp"/batch* | xargs -P "$jobs" -n1 bash -c '
set -eo pipefail
"$tmp/check" nine < "$1" 2>"$tmp/stat${1##*/}"
' _
awk '{for(i=1;i<=9;i++)a[i]+=$i}END{for(i=1;i<=9;i++)printf "%d ",a[i];print "";exit(a[1]!=67067||a[7]!=0)}' "$tmp"/stat*
lean Order67Exchange.lean
