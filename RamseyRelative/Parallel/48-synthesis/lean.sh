#!/usr/bin/env bash
# Replace only Git extraction and script location with their staged equivalents.
set -euo pipefail
src=$(cd "$1/47-lean" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 - "$src" > "$tmp/replay.sh" <<'PY'
from pathlib import Path
import sys, shlex
src=Path(sys.argv[1])
s=(src/'replay.sh').read_text()
for old,new in [
 ('src=$(cd "$(dirname "$0")" && pwd)', 'src='+shlex.quote(str(src))),
 ('git -C "$src" show "$1:RamseyRelative/$2" >', 'cat "$src/../../$2" >')]:
    if s.count(old)!=1:
        raise ValueError(old)
    s=s.replace(old,new)
print(s,end='')
PY
timeout 600s bash "$tmp/replay.sh" > "$tmp/lean"
diff -u "$src/Native.txt" "$tmp/lean"
echo "MATCH 47-lean/Native.txt"
sha256sum < "$tmp/lean"
grep -E '^(Lean |EXPECTED FAILURE|[0-9]+ (none|propext|Classical)|PASS (64|kernel|fresh))' "$tmp/lean"
