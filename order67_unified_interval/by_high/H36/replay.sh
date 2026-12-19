#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
python3 -B Check27.py
python3 -B Audit.py
bash star.sh "$@"
python3 -B Eight.py
python3 -B Replay.py
python3 -B Lower.py
