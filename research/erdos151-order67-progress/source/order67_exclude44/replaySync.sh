#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
python3 -B endpoint44.py | diff -u endpoint44.txt -
python3 -B tenEnds.py | diff -u tenEnds.txt -
python3 -B syncDomain.py | diff -u syncDomain.csv -
