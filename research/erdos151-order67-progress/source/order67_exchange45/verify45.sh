#!/usr/bin/env bash
# Run on a clean tree. Never reuse saved shards in the default mode.
set -euo pipefail
cd "$(dirname "$0")"
export GENG=${GENG:-geng}
export OUT=${OUT:-run9}
export LC_ALL=C
case ${1:-} in
  "") if [[ -e $OUT ]];then echo 'Set OUT to an unused directory or pass --resume for unchanged sources.' >&2; exit 1;fi ;;
  --resume) ;;
  *) exit 2 ;;
esac
python3 -B -c 'from pysat.solvers import Solver; assert __debug__'
for d in 8 9 10; do
  "$GENG" -qt "$d" | cmp - "../order67_exclude45/links$d.g6"
done
lean ../order67_exclude45/Order67Core22.lean
lean ../order67_exclude45_overlap/Order67Overlap.lean
lean Order67Rank22.lean
bash ../order67_exclude45_overlap/replay.sh
bash replay.sh
bash build9.sh
g++ -O3 -std=c++17 ../order67_exclude45/scan.cpp -o obj/scan
python3 -B ten.py obj/scan obj/ten obj/b2
python3 -B caps.py
obj/finish enlarge <obj/eleven >obj/enlarge2
bash census.sh
bash certify.sh
python3 -B manifest.py >obj/manifest.txt
cmp manifest.txt obj/manifest.txt
test ! -s obj/final7
test "$(wc -l <obj/final6)" = 5
cat "$OUT"/5/*.g6 | obj/finish detail >obj/five7
python3 -B cases.py
obj/current show <obj/final6 >obj/det62
python3 -B complete.py >obj/completion.log
cmp completion.txt obj/completion.log
wc -l obj/completion.log
echo 'All order-22 checks passed.'
