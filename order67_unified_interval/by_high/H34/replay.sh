#!/usr/bin/env bash
# From the reconciled Round 5 roster, with historical prerequisites imported.
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
cd "$(dirname "$0")/../.."
python3 -B by_high/H34/Audit.py
bash inactive_recurrence/round5/replay.sh
python3 -B by_high/H34/Path33.py
python3 -B by_high/H34/Path33End.py
bash integration/round5/update/Replay.sh
python3 -B by_high/H35/Check.py
python3 -B by_high/H34/Lower.py
