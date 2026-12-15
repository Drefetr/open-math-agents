"""Reconstruct the legacy rank audit's source closure without running Lean.

Run python -B Order67G11RankSources.py in a checkout with both pinned commits.
Add --out <new-directory> for inventory.json and the module tree under src/.
The inventory records explicit imports and lists modules in dependency order.
The four upstream reductions are candidates from the earlier verified archive.
Neither their identity nor that of other old cached inputs is proved here.
"""

import argparse
from collections import Counter
from hashlib import sha256
import io
import json
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile


ROOT = Path(__file__).resolve().parent
REV = "7d0c58a56ffb2d97945de3c0c24e9b7b7bb10559"
RECORD = "ab885d105579e67f297e95169add61f58f2ac509"
RANK = "Order67G11RankVerification.tar.gz"
REDUCTIONS = "Order67G11ThirteenVerification.tar.gz"
DRIVER = "Order67G11RankAudit"
PREFIXES = ("Order67", "ResidualComparison", "RootedSpokeExtension", "OMAReductions.")
LIBRARIES = {"Init", "Lean", "Mathlib", "Std", "FormalConjectures"}
GENERATOR = "Order67FourFiveEighteenRupCertificates.py"
ATLAS = "Order67ResidualTwelveExactAtlasData.lean"
CUTS = "order67_eighteen_cut_replay"
ASSEMBLY = "Order67FourFiveEighteenRupVerifiedDensity"
WARNING = ("Source reconstruction only. Five modules were recompiled for the archived "
           "rank audit. The cached imports have no revision-matched build evidence.")


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(data):
    return sha256(data).hexdigest()


def git(*args, data=None):
    return subprocess.check_output(["git", *args], cwd=ROOT, input=data)


def archive(data, expected):
    require(digest(data) == expected, "Archive SHA-256 mismatch")
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as tar:
        files = {}
        for item in tar:
            require(item.isfile() and item.name not in files, item.name)
            files[item.name] = tar.extractfile(item).read()
    return files


def archived_audit():
    raw = git("show", f"{RECORD}:{RANK}")
    files = archive(raw, "6e363ae0213b7b4f1c7ac9270e5e3b50c46e8cb0e3a464dcc01cc75f7edacc1f")
    manifest = json.loads(files["manifest.json"])
    require(manifest["revision"] == REV and manifest["driver"] == DRIVER, "Wrong audit")
    rebuilt = manifest["modules"]
    require(len(rebuilt) == 5 and DRIVER+".lean" in rebuilt, "Unexpected rebuild set")
    for path, entry in rebuilt.items():
        log = files[path[:-5]+".log"]
        require(digest(log) == entry["log_sha256"], f"Log mismatch at {path}")
    audit = files[DRIVER+".log"].decode("utf-16").replace("\r", "")
    rows = re.findall(r"^MODULE (\S+) (\d+)$", audit, re.M)
    counts = {name: int(n) for name, n in rows}
    require(len(counts) == len(rows) == 5262 and sum(counts.values()) == 117516 and
            "VERIFIED 5262 modules and 117516 constants" in audit.splitlines(),
            "Unexpected archived inventory")
    return counts, rebuilt, digest(raw)


def snapshot(counts):
    # Use blob IDs for batch reads to avoid thousands of Git tree walks.
    names, selected = {}, {}
    for row in git("ls-tree", "-rz", REV).split(b"\0"):
        if not row:
            continue
        head, path = row.decode().split("\t", 1)
        name = path.split("/")[-1][:-5]
        if path.endswith(".lean") and (name in counts or name == DRIVER or
                                       name.startswith(("AtlasCoverageStep", "AtlasRawStep"))):
            require(name not in names, f"Ambiguous source for {name}")
            names[name] = path
        elif not (path in (GENERATOR, REDUCTIONS) or path.startswith(CUTS+"/")):
            continue
        selected[path] = head.split()[2]
    stream = io.BytesIO(git("cat-file", "--batch",
                            data="".join(x+"\n" for x in selected.values()).encode()))
    blobs = {}
    for path, oid in selected.items():
        actual, kind, size = stream.readline().decode().split()
        require(actual == oid and kind == "blob", f"Missing Git blob {path}")
        data = stream.read(int(size))
        require(len(data) == int(size) and stream.read(1) == b"\n", f"Short read at {path}")
        blobs[path] = data
    return names, blobs


def reductions(raw):
    files = archive(raw, "3ad56cdba448952d7133762d3425e69004e32e90e2db0dc813dd3d12377966c2")
    entries = json.loads(files["manifest.json"])["modules"]
    result = {}
    for path, data in files.items():
        if re.fullmatch(r"OMAReductions/\w+\.lean", path):
            name = path[:-5].replace("/", ".")
            require(entries[name]["source"] == digest(data), f"Reduction mismatch {name}")
            result[name] = (f"{REDUCTIONS}/{path}", data)
    require(len(result) == 4, "Expected four archived reductions")
    return result


def regenerate(blobs):
    # The pinned generator verifies the individual CNF and LRAT digests.
    inputs = [GENERATOR, ATLAS, CUTS+"/manifest.json"]
    for i in range(8):
        for j in range(3):
            inputs.extend(f"{CUTS}/exterior-{i}-width-{j}.{ext}" for ext in ("cnf", "lrat"))
    require(digest(blobs[GENERATOR]) ==
            "98277bb1819304aabf8d199d40a38127d4d4ed975d6e6955e61b277251e88af9",
            "Unexpected generator")
    with tempfile.TemporaryDirectory(prefix="rank-sources-") as tmp:
        root = Path(tmp)
        (root / CUTS).mkdir()
        for path in inputs:
            (root / path).write_bytes(blobs[path])
        subprocess.run([sys.executable, "-I", "-B", GENERATOR, CUTS, "generated",
                        "--block-size", "64"], cwd=root, check=True, stdout=subprocess.PIPE)
        generated = {f.stem: ("generated/"+f.name, f.read_bytes())
                     for f in (root / "generated").glob("*.lean")}
    require(generated.pop(ASSEMBLY)[1] == blobs[ASSEMBLY+".lean"],
            "Generated assembly differs from its tracked source")
    require(len(generated) == 80, "Expected 80 further replay modules")
    return generated, {path: digest(blobs[path]) for path in inputs}


def imports(data, name):
    # All import statements in this pinned closure are one module per line.
    result = []
    for line in data.decode("utf-8-sig").splitlines():
        if re.match(r"\s*(?:(?:public|meta)\s+)*import\b", line):
            match = re.fullmatch(r"import ([\w.«»]+) *", line)
            require(match, f"Unhandled import in {name}: {line!r}")
            result.append(match[1])
    return result


def inventory():
    counts, rebuilt, record_hash = archived_audit()
    names, blobs = snapshot(counts)
    sources = {n: (p, blobs[p]) for n, p in names.items()}
    generated, inputs = regenerate(blobs)
    for extra in (generated, reductions(blobs[REDUCTIONS])):
        require(not sources.keys() & extra.keys(), "Duplicate generated or archived module")
        sources.update(extra)
    for path, entry in rebuilt.items():
        require(digest(blobs[path]) == entry["git_sha256"] == entry["local_sha256"],
                f"Recompiled source differs from the pinned tree: {path}")
    ordered, stack, external = {}, set(), set()
    positions = {n: index for index, n in enumerate(counts, 1)}

    def visit(name):
        if name.split(".")[0] in LIBRARIES:
            external.add(name)
            return
        if name in ordered:
            return
        require(name not in stack, f"Import cycle at {name}")
        require(name in sources, f"No source for {name}")
        stack.add(name)
        path, data = sources[name]
        deps = imports(data, name)
        for dep in deps:
            visit(dep)
        stack.remove(name)
        ordered[name] = {"origin": path, "sha256": digest(data), "imports": deps,
                         "audit_position": positions.get(name), "audit_count": counts.get(name),
                         "recompiled": path in rebuilt}

    visit(DRIVER)
    scanned = {n for n in ordered if n != DRIVER and n.startswith(PREFIXES)}
    require(scanned == counts.keys(), f"Audit/source difference: {sorted(scanned ^ counts.keys())}")
    require(ordered.keys() == sources.keys(), f"Unreached modules: {sorted(sources.keys()-ordered.keys())}")
    omitted = ordered.keys()-scanned-{DRIVER}
    require(len(omitted) == 79 and all(n.startswith(("AtlasCoverageStep", "AtlasRawStep"))
                                       for n in omitted), "Unexpected unaudited imports")
    # Matching module names does not establish matching import edges. The
    # archived module listing actually puts one importer before its dependency.
    inversions = [(name, dep) for name in counts for dep in ordered[name]["imports"]
                  if dep in counts and positions[name] < positions[dep]]
    info = {"revision": REV, "driver": DRIVER, "caveat": WARNING,
            "record_revision": RECORD, "rank_archive_sha256": record_hash,
            "reductions_archive_sha256": digest(blobs[REDUCTIONS]),
            "generator_inputs": inputs, "block_size": 64,
            "archived_order_inversions": inversions,
            "external_imports": sorted(external), "modules": ordered}
    return info, sources


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="Create a new directory with inventory and sources")
    args = parser.parse_args()
    info, sources = inventory()
    data = (json.dumps(info, indent=2, ensure_ascii=False)+"\n").encode()
    require(digest(data) == "7db8f8e9972f59b2c0ca66f8970a5cc0502929ed466d05c33b02839975c7adc7",
            "Reconstructed sources or import graph differ from the frozen inventory")
    groups = Counter(p.rpartition("/")[0] or "repository root" for p, _ in sources.values())
    print(REV, len(sources), "sources including the driver")
    for group, count in sorted(groups.items()):
        print(group, count)
    print("Archived prefix scan: 5262 imports, 117516 constants. Outside the scan: 79 atlas imports.")
    for name, dep in info["archived_order_inversions"]:
        print("Archived order differs from source dependency order:", name, "imports", dep)
    print("Inventory SHA256", digest(data))
    print(WARNING)
    if args.out:
        args.out.mkdir(parents=True, exist_ok=False)
        (args.out / "inventory.json").write_bytes(data)
        for name, (_, source) in sources.items():
            path = (args.out / "src" / Path(*name.split("."))).with_suffix(".lean")
            path.parent.mkdir(parents=True, exist_ok=True)
            with path.open("xb") as file:
                file.write(source)


if __name__ == "__main__":
    main()
