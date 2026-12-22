#!/usr/bin/env bash
# From the v2 directory, choose a new work directory or a v1 search cache.
set -euo pipefail
unset PYTHONOPTIMIZE
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
mode=${1:---full}
work=${2:-$(mktemp -d)}
mkdir -p "$work"
work=$(cd "$work" && pwd)
[[ "$work" != "$PWD" ]]
sha256sum --quiet -c Inputs.sha256
sha256sum --quiet -c Outputs.sha256
(cd ..; sha256sum --quiet -c Inputs.sha256)
(cd ../v1; sha256sum --quiet -c Outputs.sha256)
case $mode in
    --full) bash ../Replay.sh --full "$work" ;;
    --cached) test -f "$work/hall.cpp" || { echo 'Supply the full v1 or v2 work directory as argument 2.' >&2; exit 2; } ;;
    *) echo 'Usage: bash Replay.sh [--full|--cached] [work-directory]' >&2; exit 2;;
esac
if command -v lean >/dev/null; then
    bash ../../../pure_neighbourhoods/round3/replay.sh --lean
    lean Prefix.lean
else
    bash ../../../pure_neighbourhoods/round3/replay.sh
    echo 'Lean unavailable, skipping arithmetic proofs'
fi
python3 -B Refresh.py "$work"
gzip -dc Joint2.csv.gz | cmp - "$work/refresh/Joint2.csv"
for f in Additional.csv Groups2.csv Counts2.csv Prefixes.csv; do cmp "$f" "$work/refresh/$f"; done
echo 'All v2 outputs agree.'
