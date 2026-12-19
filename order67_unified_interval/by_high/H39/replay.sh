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
python3 Span.py "$@"
python3 Check.py
python3 Audit.py
