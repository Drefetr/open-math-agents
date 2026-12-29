#!/usr/bin/env bash
# From a Git checkout containing all pins. Never run from a bare export.
set -euo pipefail
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
cd "$(git -C "$here" rev-parse --show-toplevel)"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -B "$here/stage.py" "$tmp/tree"
p="$tmp/tree/RamseyRelative/Parallel"
# Pin object access for scripts launched from the temporary overlay.
export GIT_DIR="$(git rev-parse --absolute-git-dir)"
export GIT_WORK_TREE="$tmp/tree"
timeout 180s node "$here/profiles.js" > "$tmp/profiles"
diff -u "$here/Profiles.txt" "$tmp/profiles"
timeout 600s node "$here/projection.js" > "$tmp/projection"
diff -u "$here/Projection.txt" "$tmp/projection"
cat "$tmp/profiles" "$tmp/projection"
timeout 30s python3 -B "$p/50-exchange/check.py"
timeout 30s python3 -B "$p/52-six/check.py" > "$tmp/52"
diff -u "$p/52-six/Replay.txt" "$tmp/52"
timeout 30s python3 -B "$p/54-joint/check.py"
bash "$p/56-escape/replay.sh"
bash "$p/58-audit/replay.sh" --pins
if [[ ${1:-} == --lean ]]; then
    bash "$p/59-gap/replay-credit.sh"
fi
echo "PASS selected replays"
