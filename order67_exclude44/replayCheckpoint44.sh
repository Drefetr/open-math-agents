#!/usr/bin/env bash
# Run the terminal checks and the included standalone Lean files.
# Earlier large censuses are dependencies. See Order67Finish44.md.
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
lean --version
for f in ../order67_exclude46/Order67Core21.lean \
         ../order67_exclude45/Order67Core22.lean \
         ../order67_exclude45_overlap/Order67Overlap.lean \
         ../order67_exchange45/Order67{Exchange,Rank22}.lean \
         prior/order67_forty_six_exclude{93/Order67Exclude93,94/Order67Exclude94}.lean \
         Order67Rank23.lean Order67Closing44.lean; do
  echo "Checking $f"
  lean "$f" | tee "$t/lean"
  if grep -Eq "sorryAx|declaration uses 'sorry'" "$t/lean"; then exit 1; fi
done
bash replayFinish44.sh 2>&1 | tee "$t/finish"
diff -Z replayFinish44.log "$t/finish"
bash replayPrivate44.sh
echo "Order-67 checkpoint checks passed."
