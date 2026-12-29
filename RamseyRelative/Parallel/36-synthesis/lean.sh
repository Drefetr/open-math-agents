#!/usr/bin/env bash
# Adapt only the Git lookup in the pinned 35 script to read the verified overlay.
set -euo pipefail
src=$(cd "$1/35-lean" && pwd)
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
for log in Negative Native; do
  bash "$tmp/replay.sh" "${log,,}" > "$tmp/$log"
  diff -u "$src/$log.txt" "$tmp/$log"
  echo "MATCH $log.txt"
  sha256sum < "$tmp/$log"
  tail -n 3 "$tmp/$log"
done
