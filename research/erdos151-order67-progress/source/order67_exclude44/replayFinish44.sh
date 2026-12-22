#!/usr/bin/env bash
# Terminal verification from the stored survivors. The earlier census and
# reduction replays are described in Order67Finish44.md and its references.
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
case ${1:-} in
    '') bash replayFinishTen.sh --short
        bash replayElevenSide.sh --short
        bash replayIndependentNine.sh --short ;;
    --local) ;;
    *) echo 'Expected no arguments or --local' >&2; exit 2 ;;
esac
g++ -std=c++17 -O3 twelveGroups.cpp -o "$t/groups"
"$t/groups" | cmp twelveGroups.txt -
echo "Checked all 77 private-group labellings"
python3 -B directNine.py
g++ -std=c++17 -O3 checkDirectNine.cpp -o "$t/links"
"$t/links"
echo "The maximum-nine inequalities contradict rank."
