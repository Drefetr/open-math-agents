#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for check in pairs.py projection.py PureClipping.py deletion_rows.py verify.py joint.py; do
    python3 -B "$check"
done
