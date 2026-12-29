#!/usr/bin/env bash
# Pass the staged RamseyRelative directory followed by the arguments of 11.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
stage=$(cd "$1" && pwd)
shift
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
mkdir -p "$build"/Parallel
cp -r "$stage"/{DegreeThree,Components,Bipartite,Private} "$build/"
cp -r "$stage"/Parallel/11-lean "$build/Parallel/"
module="$build/Parallel/11-lean"
cp "$here"/Budget.lean "$module/"
sed -i -e 's/Deletion,Audit/Deletion,Budget,Audit/' \
       -e 's/Deletion Audit)/Deletion Budget Audit)/' "$module"/replay.sh
bash "$module"/replay.sh "$@" | tee "$build"/log
for thm in no_budget_extension y_pair_forces incompatible_traces no_extension_of_flips; do
    grep -F "Direct.$thm' depends on axioms" "$build"/log > /dev/null
done
