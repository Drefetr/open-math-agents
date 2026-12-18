#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -B boundary24.py
python3 -B coverage.py
python3 -B local.py
python3 -B rank_audit.py
g++ -std=c++17 -O3 links.cpp -o "$tmp/links"
"$tmp/links"
python3 -B projection.py --audit
python3 -B tables.py
if command -v lean >/dev/null; then
    lean Inactive.lean
else
    echo "Lean unavailable. Run lean Inactive.lean separately." >&2
fi
