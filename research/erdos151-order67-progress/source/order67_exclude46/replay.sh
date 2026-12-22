#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export GENG=${GENG:-geng}
"$GENG" -t 7 > links7.g6
"$GENG" -t 9 > links9.g6
bash scan.sh
sha256sum -c expected.sha256
python3 check_links.py
python3 finish.py
