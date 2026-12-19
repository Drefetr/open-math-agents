#!/usr/bin/env bash
# Run in an LF checkout. New work files always go outside this directory.
set -euo pipefail
unset PYTHONOPTIMIZE
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
here=$PWD
root=$(cd ../.. && pwd)
mode=${1:---check}
work=${2:-$(mktemp -d)}
mkdir -p "$work"
work=$(cd "$work" && pwd)
[[ $work != "$here" && $work != "$here/v1" ]]
echo "Round three $mode in $work"
sha256sum --quiet -c Inputs.sha256
(cd ..; for f in JointInputs PairInputs TerminalInputs; do sha256sum --quiet -c "$f.sha256"; done)
(cd v1; sha256sum --quiet -c Outputs.sha256)
python3 -B "$root/hall/ReplayFrontier.py"
(cd "$work"; python3 -B "$root/hall/Order67HallStreams.py" "$root"
 for name in Order67HallExcluded.csv Order67HallSlack.csv; do cmp "$name" "$root/hall/$name"; done)
python3 -B CrossingHall.py
python3 -B Direct.py
if command -v lean >/dev/null; then lean Hall.lean; else echo 'Lean unavailable, skipping Hall.lean'; fi
case $mode in
  --check)
    for name in Hall Joint; do gzip -dc "v1/$name.csv.gz" > "$work/$name.csv"; done
    gzip -dc v1/Points.csv.gz | tail -n +2 > "$work/Joint.points"
    python3 -B -c 'import Search as s, sys
old,_,_,want=s.baseline()
s.queries(s.Path(sys.argv[1]),want,old)' "$work"
    ;;
  --full|--cached)
    python3 -B Private.py
    (cd ..
     if [[ $mode == --full ]]; then
        bash RoundTwo.sh --full "$work"
        python3 -B Terminal.py "$work"
        python3 -B BridgeJoin.py
        python3 -B TwoEnds.py
        python3 -B OmitAudit.py
        python3 -B NormalAudit.py
        (cd ../simultaneous_selection/transition; python3 -B Two.py; python3 -B Pages.py)
     else
        (cd "$work"; sha256sum --quiet -c "$here/../Layer.sha256")
        python3 -B Terminal.py "$work" --cached
     fi)
    python3 -B Search.py "$work"
    ;;
  *) echo 'Usage: bash Replay.sh [--check|--full|--cached] [work-directory]' >&2; exit 2;;
esac
python3 -B Signs.py "$work"
python3 -B Report.py "$work"
{ echo 'H,a,E,D,e,j,u,t,aa,m,offset,mask'; cat "$work/Joint.points"; } > "$work/Points.csv"
for file in v1/*.csv.gz; do
    gzip -dc "$file" | cmp - "$work/$(basename "$file" .gz)"
done
for file in v1/*.csv; do cmp "$file" "$work/$(basename "$file")"; done
echo 'All v1 outputs agree.'
