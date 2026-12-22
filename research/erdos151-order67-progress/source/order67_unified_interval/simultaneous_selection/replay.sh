#!/bin/sh
# All paths are relative to this file. Run with Python >= 3.10 and g++.
set -eu
cd "$(dirname "$0")"
for file in colour/ColourSelection colour/PureReduction upper/Upper33 upper/Upper40 \
    upper/Collapse upper/Triple upper/Residual upper/Anchor SmallSelection Reinsertion Frontier Join \
    Select Barrier Interval
do
    printf '\nChecking %s\n' "$file"
    python3 -B "$file.py"
done
