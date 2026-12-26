"""Assemble an isolated project from the patch and the pinned repository."""
from pathlib import Path
import csv
import hashlib
import shutil
import sys

here = Path(__file__).resolve().parent
project = here / "project"
if project.exists():
    sys.exit("The project directory already exists. Use that copy or move it before staging again.")
sources = {}
with (here / "SOURCES.tsv").open(encoding="utf-8") as file:
    for row in csv.DictReader(file, delimiter="\t"):
        rel = Path(row["module"].replace(".", "/") + ".lean")
        source = (here.parent.parent if row["origin"] == "baseline" else here / "sources") / rel
        content = source.read_bytes()
        if hashlib.sha256(content).hexdigest() != row["sha256"]:
            content = content.replace(b"\r\n", b"\n")
        if hashlib.sha256(content).hexdigest() != row["sha256"]:
            sys.exit(f"Source differs from the verified baseline or overlay: {source}")
        sources[rel] = content
project.mkdir()
for rel, content in sources.items():
    (project / rel).parent.mkdir(exist_ok=True, parents=True)
    (project / rel).write_bytes(content)
for file in ["ReplayPrices19.py", "rebuild.py", "SOURCES.tsv", "lean-toolchain",
             "lakefile.toml", "mathlib-roots.txt", "Cap18Verification.md", "Cap18Audit.txt"]:
    shutil.copyfile(here / file, project / file)
print(f"Verified and assembled {len(sources)} sources in {project}")
