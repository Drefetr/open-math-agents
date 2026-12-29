#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
lean --version
for name in Stars80 Completion80 Slots80; do
    lean -DwarningAsError=true -o "$build/$name.olean" "$name.lean" | tee "$build/$name.log"
    python3 -B - "$build/$name.log" "$name" <<'PY'
from pathlib import Path
import re, sys
text = Path(sys.argv[1]).read_text()
expected = re.findall(r'^#print axioms (\w+)$', Path(sys.argv[2]+'.lean').read_text(), re.M)
reports = re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", text)
if not reports or [r[0].split('.')[-1] for r in reports] != expected:
    raise SystemExit("missing or mismatched axiom report")
for theorem, used in reports:
    extra = {x.strip() for x in used.split(',') if x.strip()} - {'propext','Classical.choice','Quot.sound'}
    if extra:
        raise SystemExit(f"{theorem} uses {extra}")
PY
    leanchecker --fresh --verbose "$name"
done
python3 -B check.py
