"""Lock the reachable historical sources and the smaller adapter graph separately."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
import Order67G11Rebuild as historical

TARGET = "Order67G11TwentyFive"
DECL = "Erdos151.Order67.safe_fourteen_of_at_most_twenty_five_high"
TOOLCHAIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
PIN = "a219b4f1297a98750c41e0998e232eec9b413dc0e1a78c06ce96255ddad4277c"
PACKAGE = "order67_lean.endpoint25."
BUILD = HERE.parent / "build"


def require(test, msg):
    if not test:
        raise SystemExit(msg)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def inputs():
    manifest = (BUILD / "dependency_manifest.json").read_bytes()
    require(digest(manifest) == PIN, "Build manifest changed")
    return json.loads(manifest)


def historical_graph(reductions, rev):
    rev = subprocess.check_output(["git", "rev-parse", "--verify", rev + "^{commit}"],
                                  cwd=ROOT, text=True).strip()
    pin = inputs()["archive"]
    command = [sys.executable, "-B", str(BUILD / "ExtractReductions.py"),
               "--archive", str(ROOT / pin["name"]), "--out", str(reductions),
               "--expected-sha256", pin["sha256"]]
    record = json.loads(subprocess.check_output(command))
    require(record["source_revision"] == pin["source_revision"] and
            {n: v["sha256"] for n, v in record["members"].items()} == pin["members"],
            "OMAReductions input mismatch")
    files, deps = historical.snapshot(rev, reductions, TARGET)
    require(len(files) == 724 and "Order67G11FrontierReduction" not in files,
            "Unexpected narrow closure")
    rows = []
    for mod, (path, data) in files.items():
        text = data.decode("utf-8-sig")
        imports = historical.IMPORT.findall(text)
        require([x for x in imports if x in files] == deps[mod], f"Imports of {mod}")
        if not mod.startswith("OMAReductions."):
            require((ROOT / path).read_text(encoding="utf8") == text.replace("\r\n", "\n"),
                    f"Working tree differs from the snapshot at {path}")
        rows.append(" ".join([digest(data), mod, *imports]) + "\n")
    # Each entry includes every direct source import, including external modules.
    contents = "".join(rows).encode()
    require((HERE / "Imports.txt").read_bytes().replace(b"\r\n", b"\n") == contents,
            "Changed narrow import or source digest")
    print(f"{rev}  {len(files)} sources, {sum(map(len, deps.values()))} internal imports, "
          f"no FrontierReduction, inventory {digest(contents)}", flush=True)


def focused(test):
    order = {}
    external = set()

    def add(mod):
        if mod in order or mod == "Init":
            return
        if mod.startswith("Mathlib."):
            external.add(mod)
            return
        require(mod.startswith("order67_lean.") or mod == "Order67BareEdges",
                f"Unexpected adapter dependency {mod}")
        path = Path(*mod.split(".")).with_suffix(".lean")
        data = (ROOT / path).read_text(encoding="utf8")
        for dep in re.findall(r"^import (\S+)$", data, re.M):
            add(dep)
        order[mod] = path

    add(PACKAGE + test)
    pins = "".join(f"{digest((ROOT / p).read_text(encoding='utf8').encode())} {m}\n"
                   for m, p in order.items() if not m.startswith(PACKAGE))
    expected = {
        "Consumer": "ae001648f868b9ca18bd0f1ec2ed09478ca22233d4db7d33331a43b94bdfeadf",
        "OriginalCheck": "1636beb89577cddbf53431e27b26d68af7b33a3bf854e2403cd5f4da117f0675",
    }
    require(digest(pins.encode()) == expected[test], f"Changed dependencies of {test}")
    return order, external
