#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B ../../hall/ReplayFrontier.py
for file in Boards Pair Three Stars Replay Zero Routes Audit
do
    echo "Checking $file.py"
    python3 -B "$file.py"
done
for file in Zero Stars Joint
do
    lean "$file.lean"
done
