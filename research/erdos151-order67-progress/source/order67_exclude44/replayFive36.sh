#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bash runEdge36.sh five36.py fivePre fiveCounts domainFive36.csv "$@"
python3 -B matchExtrema36.py domainFive36.csv | cmp domainMatched36.csv -
