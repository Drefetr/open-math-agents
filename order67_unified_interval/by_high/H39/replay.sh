#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
if [[ -f ../../critical_transfer/round17/After.csv.gz ]]; then
    cmp Round17.csv.gz ../../critical_transfer/round17/After.csv.gz
    cmp Populations.csv ../../critical_transfer/round17/Populations.csv
fi
python3 Cycle.py Populations.csv
python3 I27.py
python3 Hall.py
python3 Weight28.py
if [[ $# == 0 ]]; then
    scratch=$(mktemp -d)
    trap 'rm -rf -- "$scratch"' EXIT
    python3 - "$scratch" <<'PYTHON'
import sys
from pathlib import Path
import Span
cache = Path(sys.argv.pop())
Span.caps()
Span.run(cache)
PYTHON
    set -- "$scratch"
else
    [[ $# == 1 ]]
    python3 Span.py "$1"
fi
python3 Steps.py "$1" 124
python3 Boundary63.py "$1"
python3 Short.py
python3 Steps.py "$1" 125
python3 Lower/Replay.py "$1"
python3 Exterior/Verify.py "$1"
python3 Check.py
python3 Audit.py
