#!/bin/sh
set -eu
cd "$(dirname "$0")"
for proof in BeforeCompletion Canonical SmallCut Eleven ZeroBoundary OldHigh Universal Promote Strict25 No14 MaxNine31 Corners31 HighDegree No13 Population16 Replay Restart Layer Complete
do
    printf '\n%s\n' "$proof"
    python3 -B "$proof.py"
done
python3 -B Bridge.py "$@"
python3 -B Omit.py
