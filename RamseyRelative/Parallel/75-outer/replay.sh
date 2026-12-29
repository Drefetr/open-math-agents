#!/usr/bin/env bash
# Run from the fork with the Git objects in Pins.json available.
set -euo pipefail
export LC_ALL=C LEAN_NUM_THREADS=2
unset LEAN_PATH
src=$(cd "$(dirname "$0")" && pwd)
math=$(cd "${1:?usage: bash replay.sh MATHLIB [--with-58]}" && pwd)
[[ $# == 1 || ( $# == 2 && $2 == --with-58 ) ]]
repo=$(git -C "$src" rev-parse --show-toplevel)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp/58" "$tmp/build"
bin=$(cd "$math" && lean --print-prefix)/bin
paths=$(cd "$math" && lake env printenv LEAN_PATH)
cd "$tmp/build"
python3 -B - "$src" "$repo" "$math" "$bin" <<'PY'
import json, subprocess, sys
from pathlib import Path
src,repo,math,bin_dir = map(Path,sys.argv[1:])
pins = json.loads((src/'Pins.json').read_text())
def run(*args):
    return subprocess.check_output(args)
def git(root,*args):
    return run('git','-C',root,*args).decode().strip()
version = run(bin_dir/'lean','--version').decode().strip()
if ('version ' + pins['lean'] + ',') not in version or pins['lean_commit'] not in version:
    raise SystemExit('wrong Lean version')
print(version)
if git(math,'rev-parse','HEAD') != pins['mathlib']:
    raise SystemExit('wrong mathlib revision')
git(math,'diff','--exit-code','HEAD','--')
print('mathlib',pins['mathlib'])
modules = []
for item in pins['sources']:
    folder,sha = item['folder'],item['commit']
    tree = sha+':RamseyRelative/Parallel/'+folder
    if git(repo,'rev-parse','--verify',tree) != item['tree']:
        raise SystemExit('tree mismatch: '+folder)
    print(folder,sha,item['tree'])
    if folder == '58-audit':
        subprocess.run(['tar','-x','-C','../58'],input=run('git','-C',repo,'archive',tree),check=True)
    for mod in item['modules']:
        file = Path(mod+'.lean')
        if file.exists():
            raise SystemExit('module collision: '+mod)
        if folder == '58-audit':
            data = (Path('../58')/file).read_bytes()
        else:
            data = run('git','-C',repo,'show',tree+'/'+file.name)
        file.write_bytes(data)
        modules.append(mod)
Path('../deps').write_text('\n'.join(modules)+'\n')
PY
if [[ ${2-} == --with-58 ]]; then
  bash ../58/check-lean.sh "$math" > ../run58.txt
  diff -u ../58/Lean.txt ../run58.txt
  echo 'Separate 58 kernel replay matched Lean.txt' >&2
fi
mapfile -t deps < ../deps
ours=(OuterMarkers75 OuterSignals75 OuterSelector75 OuterCapMap75 OuterLayout75
  OuterGraph75 OuterRaw75 OuterCopies75 Outer75 Realise75 Audit75)
cp "$src"/*.lean .
diff -u <(printf '%s.lean\n' "${deps[@]}" "${ours[@]}" | sort) <(printf '%s\n' *.lean | sort)
sha256sum "${ours[@]/%/.lean}"
export LEAN_PATH="$PWD:$paths"
for mod in "${deps[@]}" "${ours[@]}"; do
  echo "checking $mod"
  timeout 360 "$bin/lean" -j2 -DwarningAsError=true -o "$mod.olean" "$mod.lean" | tee "$mod.out"
done
python3 -B - "${ours[@]}" <<'PY'
import re,sys
from pathlib import Path
public = []
for mod in sys.argv[1:]:
    ns = []
    code = Path(mod+'.lean').read_text()
    if re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',code):
        raise SystemExit('forbidden token in '+mod)
    for line in code.splitlines():
        if line.startswith('namespace '):
            ns.append(line[10:])
        if line.startswith('end ') and ns.pop() != line[4:]:
            raise SystemExit('unexpected namespace in '+mod)
        m = re.match(r'^theorem ([\w.]+)',line)
        if m:
            public.append('.'.join(ns+[m[1]]))
    if ns:
        raise SystemExit('unclosed namespace: '+mod)
audit = Path('Audit75.lean').read_text().splitlines()
def declarations(cmd):
    return [s[len(cmd):] for s in audit if s.startswith(cmd)]
expected = declarations('#check ')
if (not public or len(set(expected)) != len(expected) or not set(public) <= set(expected)
        or expected != declarations('#print axioms ')):
    raise SystemExit('incomplete checks')
seen = []
for line in Path('Audit75.out').read_text().splitlines():
    if 'axioms' not in line:
        continue
    m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])",line)
    if not m or (m[2] and not set(m[2].split(', ')) <= {'propext','Classical.choice','Quot.sound'}):
        raise SystemExit('unexpected axiom report: '+line)
    seen.append(m[1])
if seen != expected:
    raise SystemExit('incomplete axiom report')
print(len(seen),'axiom reports checked, including all',len(public),'public theorems')
PY
for mod in "${ours[@]}"; do
  timeout 360 "$bin/leanchecker" -v "$mod"
done
timeout 1800 "$bin/leanchecker" -v --fresh Audit75
echo 'kernel replay passed'
