#!/usr/bin/env bash
# Adapt just the input lookup to the verified overlay. Keep 23's SHA-256 checks.
set -euo pipefail
src=$(cd "$1/23-lean" && pwd)
mode=${2:-native}
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
python3 - "$src" > "$tmp/replay.sh" <<'PY'
from pathlib import Path
import shlex, sys
src = Path(sys.argv[1])
s = (src/'replay.sh').read_text()
for old,new in [
        ('src=$(cd "$(dirname "$0")" && pwd)', 'src='+shlex.quote(str(src))),
        ('git -C "$src" show "$pin:RamseyRelative/Parallel/11-lean/$f" > "$f"',
         'cp "$src/../11-lean/$f" "$f"')]:
    if s.count(old) != 1:
        raise ValueError(old)
    s = s.replace(old,new)
print(s, end='')
PY
case "$mode" in
  native) export FRESH=1; log=Native ;;
  negative) log=Negative ;;
  wasm33) log=Wasm33 ;;
  wasm34) log=Wasm34 ;;
  *) exit 2 ;;
esac
bash "$tmp/replay.sh" "$mode" "${3:-}" > "$tmp/log"
if [[ $mode == native ]]; then
    grep -Fx 'PASS fresh kernel replay of Audit with imports' "$tmp/log"
    sed -i '/^replaying Audit with --fresh$/d;/^PASS fresh kernel replay of Audit with imports$/d' "$tmp/log"
fi
diff -u "$src/$log.txt" "$tmp/log"
sha256sum < "$tmp/log"
echo "MATCH $log.txt"
