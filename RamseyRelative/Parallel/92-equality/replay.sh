#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
export LEAN_PATH="$tmp" ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
version=$(lean --version)
echo "$version"
[[ $version == *'version 4.33.1,'* && $version == *819816b2e0a3bf405af45ae5c7af2491d8f5bee6* ]]
checker="$(lean --print-prefix)/bin/leanchecker"
modules=()
while read -r pin blob path; do
  f=${path##*/}
  if [[ ${1:-} == --staged ]]; then
    cp "$root/$path" "$f"
  else
    git -C "$root" show "$pin:$path" > "$f"
  fi
  [[ $(git hash-object "$f") == "$blob" ]]
  if [[ $f == *.lean ]]; then modules+=("${f%.lean}"); fi
done < "$here/Inputs.txt"
[[ ${#modules[@]} == 24 ]]
patch --batch --fuzz=0 Capacity.lean < Capacity.patch
own=(Return92 Three92 Pairs92 Audit92)
for m in "${own[@]}"; do cp "$here/$m.lean" .; done
if grep -Enw 'sorry|admit|axiom|native_decide|sorryAx' *.lean; then exit 1; fi
for m in "${modules[@]}" "${own[@]}"; do
  lean -j2 -o "$m.olean" "$m.lean" > "$m.log" 2>&1 || { cat "$m.log"; exit 1; }
  if grep -E 'sorryAx|declaration uses .sorry.|: (error|warning)[:(]' "$m.log"; then exit 1; fi
  echo "PASS $m"
done
for m in "${own[@]}"; do "$checker" -v "$m"; done
cat Audit92.log
python3 -B - <<'PY'
from pathlib import Path
import re
log = Path('Audit92.log').read_text()
names = re.findall(r'^#check (\S+)', Path('Audit92.lean').read_text(), re.M)
public = [n for f in ('Return92', 'Three92', 'Pairs92') for n in
          re.findall(r'^theorem (\S+)', Path(f + '.lean').read_text(), re.M)]
if names != public or len(set(names)) != 10:
    raise SystemExit('unexpected inventory')
for n in names:
    name = re.escape('Erdos151.RamseyRelative.Gap.Return92.' + n)
    match = re.findall(r"^'" + name + r"' depends on axioms:\s*\[([^\]]*)\]$", log, re.M)
    if len(match) != 1 or set(match[0].split(', ')) - {'propext','Classical.choice','Quot.sound'}:
        raise SystemExit('check dependencies for ' + n)
print('PASS 10 public theorem reports')
PY
"$checker" -v --fresh Audit92
echo 'PASS fresh replay with imports'
