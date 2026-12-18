#!/usr/bin/env bash
# Run with bash from any directory. All generated intermediate files go to d.
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
here=$PWD
mode=${1:---full}
case "$mode" in
  --cached|--full|--all) ;;
  *) echo 'bash RoundTwo.sh [--full|--all|--cached] [work-directory]' >&2; exit 2;;
esac
d=${2:-$(mktemp -d)}
mkdir -p "$d"
d=$(cd "$d" && pwd)
test "$d" != "$here"
echo "Intermediate files in $d"
sha256sum --quiet -c JointInputs.sha256
if [[ "$mode" == --all ]]; then
  for name in Cut Five Price JointScore Inactive End76 Penalty; do lean "$name.lean"; done
  lean ../critical_transfer/Order25.lean
  python3 -B replay_middle.py
  for name in replay replayTen replay25 replayExtra25 replayLocal25; do bash "../critical_transfer/$name.sh"; done
  bash ../inactive_recurrence/replay.sh
  (cd ../pure_neighbourhoods
   for p in AnchorDemand Width Check Conflict; do python3 -B "$p.py"; done
   cd five
   for p in Six Seven Weight FivePatterns Concentration Membership; do python3 -B "$p.py"; done
   for p in Caps Nineteen; do g++ -std=c++17 -O3 "$p.cpp" -o "$d/$p"; "$d/$p"; done)
  (cd ../active_contacts
   bash replay.sh
   for p in family_intersection ledger small_boundary weighted_cost exterior stability link27; do python3 -B "$p.py"; done)
  bash ../simultaneous_selection/replay.sh
  (cd ../simultaneous_selection/transition
   for p in BeforeCompletion Strict25 No14 Order24 Order25 Canonical ZeroBoundary SmallCut Eleven Incidence25 Universal OldHigh MaxNine31 Corners31 Promote HighDegree No13 Restart; do
     python3 -B "$p.py"
   done)
  python3 -B original.py ../simultaneous_selection
fi
if [[ "$mode" != --cached ]]; then
  python3 -B ../simultaneous_selection/Select.py --all "$d/tree.csv"
  python3 -B selection.py "$d/tree.csv"
  python3 -B scan.py --contacts --envelope "$d/combined.csv" --output "$d/all.jsonl" > "$d/Combined.txt"
  python3 -B test_replay.py "$d/all.jsonl"
  python3 -B join.py "$d/all.jsonl" "$d/frontier.csv" "$d/final.jsonl" > "$d/Terminal.txt"
  for p in combined.csv Combined.txt frontier.csv Terminal.txt; do cmp "$p" "$d/$p"; done
  if [[ "$mode" == --all ]]; then
    bash ../inactive_recurrence/closure43/replay.sh "$d/final.jsonl"
    cp ../inactive_recurrence/closure43/Closure.lean "$d/Closure.lean"
    for name in endpoint newPrice tripleCount highLayer deficiency oneInactive oldTop; do
      printf '\n#print axioms Order67.InactiveClosure.%s\n' "$name" >>"$d/Closure.lean"
    done
    lean "$d/Closure.lean"
    (cd ../active_contacts
     python3 -B equality.py "$d/final.jsonl"
     python3 -B stability_join.py "$d/final.jsonl")
  fi
  python3 -B Harvest.py "$d/final.jsonl" "$d/input.csv"
  python3 -B Crossing.py
  python3 -B Ninth.py
  python3 -B Signed33.py
  g++ -std=c++17 -O3 ../../order67_lower33/UpperFloor.cpp -o "$d/floor"
  "$d/floor" > "$d/u.csv"
  python3 -B Project.py JointPrices.json.gz "$d/prices"
  python3 -B Project.py "$d/input.csv" "$d/u.csv" "$d/boxes"
  python3 -B Rules.py "$d/newrules"
  python3 -B Advance.py "$d/u.csv" "$d/trueE"
  python3 -B Advance.py "$d/boxes" "$d/tree.csv" "$d/next"
  python3 -B Penalty.py "$d/rates"
  python3 -B Catalogue.py "$d/origins"
fi
(cd "$d" && sha256sum -c "$here/Layer.sha256")
python3 -B End76.py "$d/input.csv"
g++ -std=c++17 -O3 -Wall -Wextra Fibre.cpp -o "$d/search"
"$d/search" "$d/newrules" "$d/prices" "$d/next" "$d/retained.csv" "$d/trueE" "$d/origins" "$d/path.csv" "$d/rates"
python3 -B Catalogue.py "$d" "$d/retained.csv" "$d/path.csv"
for file in Strata.csv Groups.csv OriginalRoutes.csv;do cmp "$file" "$d/$file";done
gzip -dc Routes.csv.gz | cmp - "$d/path.csv"
gzip -dc Residual.csv.gz | cmp - "$d/Residual.csv"
cat "$d/Strata.csv"
