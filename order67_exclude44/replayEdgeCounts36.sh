#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bash runEdge36.sh edgeCounts36.py edgePre edgeCounts domainEdgeCounts36.csv "$@"
