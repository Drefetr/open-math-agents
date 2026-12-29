#!/usr/bin/env bash
set -euo pipefail
source_dir=$(cd "$(dirname "$0")" && pwd)
python3 -B "$source_dir/check52.py"
lean --version
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work"
cd "$work"
for mod in Slots84 Rank84 Rows84 Cut84; do
  cp "$source_dir/$mod.lean" .
  lean -j1 -DwarningAsError=true -o "$mod.olean" "$mod.lean" | tee "$mod.txt"
  printf 'import %s\n' "$mod" >> Audit84.lean
done
python3 -B - <<'PY'
from pathlib import Path
import re

allowed = {"propext", "Classical.choice", "Quot.sound"}
for mod, expected in (("Slots84", 3), ("Rank84", 1), ("Rows84", 2), ("Cut84", 2)):
    log = Path(mod + ".txt").read_text()
    reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)
    if len(reports) != expected:
        raise SystemExit(f"{mod} has an unexpected number of axiom reports")
    for report in reports:
        extra = {x.strip() for x in report.split(",")} - allowed
        if extra:
            raise SystemExit(f"{mod} uses {extra}")
PY
lean -j1 -DwarningAsError=true -o Audit84.olean Audit84.lean
leanchecker --fresh Audit84
echo "Fresh kernel replay passed with all four imports"
