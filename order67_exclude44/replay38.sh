#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
dir=$PWD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
if [[ ${1:-} == --short ]];then
    python3 -B denseTable.py "$tmp/dtable.top" >"$tmp/dtable"
    python3 -B transferTable.py >"$tmp/table"
    bash broad38.sh "$tmp" --short
    exit 0
fi
bash gen38.sh "$tmp"
python3 -B denseTable.py "$tmp/dtable.top" >"$tmp/dtable"
python3 -B transferTable.py >"$tmp/table"
bash run38.sh "$tmp"
(cd "$tmp"; sha256sum -c "$dir/proof38.sha256")
if [[ ${1:-} == --broad ]];then bash broad38.sh "$tmp";fi
