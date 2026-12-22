#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
tmp=$(mktemp -d)
export tmp
trap 'rm -rf "$tmp"' EXIT
sha256sum -c peeling.sha256
cp forced11.txt "$tmp/forced"
build(){ g++ -std=c++17 -O3 -march=native "$1.cpp" -o "$tmp/$2"; }
check(){ sort "$tmp/$1" | cmp - "peel_$1.txt"; wc -l "$tmp/$1"; }
workers(){ seq 0 5 | xargs -P "${JOBS:-6}" -n1 bash -ec "$1"; }
build direct dir9
finish(){
 workers 'python3 -B tenlocal.py "$tmp" "$0" pass10 >"$tmp/tfin$0"'
 cat "$tmp"/tfin[0-5] | sort >"$tmp/tlast"
 check tlast
 workers 'python3 -B close10.py "$tmp" "$0" tlast >"$tmp/close$0"'
 cat "$tmp"/close[0-5] >"$tmp/end10"
 test ! -s "$tmp/end10"
 workers 'python3 -B ninelocal.py "$tmp" "$0" postnew >"$tmp/nfin$0"'
 cat "$tmp"/nfin[0-5] >"$tmp/end9"
 test ! -s "$tmp/end9"
 echo 'Final local survivors at ten and nine'
 wc -l "$tmp/end10" "$tmp/end9"
}
if [[ ${1:-} == --local ]]; then
 for f in pass10 ninefil postnew; do cp "peel_$f.txt" "$tmp/$f"; done
 finish
 exit
fi
build cuts gen
build two gen10
build nine peel9
mkdir "$tmp/twocuts"
awk '{print $1}' forced11.txt | xargs -P "${JOBS:-6}" -n1 bash -ec '"$tmp/gen" "$0" >"$tmp/twocuts/$0"'
workers 'python3 -B twobase.py "$tmp/forced" "$tmp/twocuts" "$0" >"$tmp/base$0"'
cat "$tmp"/base[0-5] | sort >"$tmp/base"
check base
split -n l/6 "$tmp/base" "$tmp/in2"
printf '%s\n' "$tmp"/in2?? | xargs -P "${JOBS:-6}" -n1 bash -ec '"$tmp/gen10" ../order67_exclude45/residual11_exc.txt first10.txt < "$0" >"$tmp/ext${0##*/}" 2>"$tmp/stat${0##*/}"'
cat "$tmp"/extin2?? >"$tmp/pass10"
check pass10
awk '{n+=$1}END{print n;exit(n!=121039)}' "$tmp"/statin2??
workers 'python3 -B ninebase.py "$tmp/forced" "$tmp/twocuts" "$0" >"$tmp/nn$0"'
cat "$tmp"/nn[0-5] >"$tmp/ninebase"
check ninebase
python3 -B ninefilter.py "$tmp/ninebase" >"$tmp/ninefil"
check ninefil
python3 -B maketable.py "$tmp/all9" >"$tmp/table"
split -l 1 "$tmp/ninefil" "$tmp/c9"
printf '%s\n' "$tmp"/c9?? | xargs -P "${JOBS:-6}" -n1 bash -ec '"$tmp/peel9" "$tmp/table" "$tmp/all9" <"$0" >"$tmp/o${0##*/}" 2>"$tmp/l${0##*/}"'
awk '/total/{n+=$2}END{print n;exit(n!=777862)}' "$tmp"/lc9??
cat "$tmp"/oc9?? >"$tmp/raw9"
check raw9
python3 -B ninepost.py "$tmp/twocuts" <"$tmp/raw9" >"$tmp/postnew"
check postnew
finish
