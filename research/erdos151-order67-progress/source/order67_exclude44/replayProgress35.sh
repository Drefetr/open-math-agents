#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
case ${1:-} in
 '') bash replayFinish36.sh --short ;;
 --marked) bash replayFinish36.sh --marked "$2" ;;
 --full) bash replayFinish36.sh ;;
 *) exit 2 ;;
esac
g++ -O3 -std=c++17 tenSet.cpp -o "$t/tenSet"
"$t/tenSet" | cmp tenSet.txt -
python3 -B chargeEight.py | cmp domainCharge.csv -
python3 -B lightPath.py | cmp lightPath.txt -
g++ -O3 -std=c++17 verifyPath.cpp -o "$t/path"
"$t/path"
bash replayNineLimit.sh
python3 -B contactDomain.py | cmp domainContact35.csv -
bash replayNear35.sh
python3 -B branch35.py | cmp branch35.csv -
