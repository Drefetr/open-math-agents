#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
here="$(cd -- "$(dirname -- "$0")" && pwd -P)"
build="$(mktemp -d)"
trap 'rm -rf -- "$build"' EXIT
pin=c916d9f8913a85ffe64ab36710e451eb3e782f6a
file=RamseyRelative/Parallel/78-return/Return.lean
if [[ $# == 1 ]]; then
    cp -- "$1" "$build/Return.lean"
elif git -C "$here" cat-file -e "$pin:$file" 2>/dev/null; then
    git -C "$here" show "$pin:$file" >"$build/Return.lean"
else
    curl --fail --silent --show-error --location \
        "https://raw.githubusercontent.com/Drefetr/open-math-agents/$pin/$file" \
        --output "$build/Return.lean"
fi
cp -- "$here"/{JointRepair,Fifteen,SixRoots,Cycle,SplitSites,Twenty,Guard}.lean "$build/"
cd -- "$build"
echo '2652cfd6b54ea034b8f9b4c5f4fe636f0065bef8f2f4e9a4ac7a550ec652dc93  Return.lean' | sha256sum -c -
export LEAN_PATH="$build"
lean --version
for mod in Return JointRepair Fifteen SixRoots Cycle SplitSites Twenty Guard; do
    lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
leanchecker -v --fresh Twenty
leanchecker -v --fresh Guard
python3 -B "$here/minority.py"
python3 -B "$here/check.py"
python3 -B "$here/private.py"
python3 -B "$here/witnesses.py"
python3 -B "$here/bare.py"
python3 -B "$here/mixed.py"
python3 -B "$here/guard.py"
python3 -B "$here/paths.py"
