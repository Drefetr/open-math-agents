#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
here=$(cd -- "$(dirname -- "$0")" && pwd -P)
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
pin=c916d9f8913a85ffe64ab36710e451eb3e782f6a
file=RamseyRelative/Parallel/78-return/Return.lean
if [[ $# == 1 ]]; then
    cp -- "$1" "$build/Return.lean"
elif git -C "$here" cat-file -e "$pin:$file" 2>/dev/null; then
    git -C "$here" show "$pin:$file" >"$build/Return.lean"
else
    curl -fsSL "https://raw.githubusercontent.com/Drefetr/open-math-agents/$pin/$file" -o "$build/Return.lean"
fi
cp "$here/../../JointRepair/JointRepair.lean" "$here/TwoReturn.lean" "$here/PaidRows.lean" "$build/"
cd "$build"
echo '2652cfd6b54ea034b8f9b4c5f4fe636f0065bef8f2f4e9a4ac7a550ec652dc93  Return.lean' | sha256sum -c -
export LEAN_PATH=.
lean --version | tee version
grep -q 'version 4\.33\.1,' version
for mod in Return JointRepair TwoReturn PaidRows; do
    echo "Compiling $mod"
    lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
echo 'leanchecker -v --fresh TwoReturn'
leanchecker -v --fresh TwoReturn
echo 'leanchecker -v --fresh PaidRows'
leanchecker -v --fresh PaidRows
echo 'Replay passed'
