"""Reproduce the mixed row map and compile the focused Init-only consumer."""

from collections import Counter
import gzip
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter

if not __debug__:
    raise SystemExit("Run without -O")
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CERT = HERE.parent / "certificates"
PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
LEAN = os.environ.get("LEAN", "lean")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MODULES = {
    "reduction": "Basic Degrees Finite Signing TwoTriangles Deletion Completion Stages Host Invariants",
    "certificates": "Core Sparse Host Data Mixed Root Coverage H38",
    "host38": "Counts RootGraph Comparison Charge Placement Column Incidence Bridge Tests Consumer",
}


def digests(path):
    return {name: digest for digest, name in
            (line.split() for line in path.read_text(encoding="utf-8").splitlines())}


def freeze(item):
    return tuple(map(freeze, item)) if isinstance(item, list) else item


def check_sources():
    interval = ROOT / "order67_unified_interval"
    host = interval / "by_high/H38/spanning"
    sources = digests(CERT / "sources.sha256")
    generated = digests(CERT / "generated.sha256")
    for name in ["integration/model.py", "inactive_recurrence/round5/System.py",
                 "active_contacts/deletion_rows.py", "by_high/H36/Terminal.py",
                 "by_high/H38/spanning/Host.py", "by_high/H38/spanning/Prices.json.gz"]:
        assert sha256((interval / name).read_bytes()).hexdigest() == sources[name], name
    data = (CERT / "Data.lean").read_bytes()
    assert sha256(data).hexdigest() == generated["Data.lean"]
    assert sha256((CERT / "Extract.py").read_bytes()).hexdigest() == (
        "0f1b2b239349507b3e230e2301678ae278d170589169b24f61893a205ebf2f0d")
    floors = ROOT / "order67_lower/Order67LowerFloors.py"
    assert sha256(floors.read_bytes()).hexdigest() == (
        "3d60ee3c9d2e528357a54d816c27580891dccce3c353584cc552ad2acd538b99")
    sys.path[:0] = [str(CERT), str(host), str(floors.parent)]
    import Extract
    import Host
    import Terminal
    import Order67LowerFloors

    # Arithmetic propagation only. The overlap inputs remain graph premises.
    floors11 = Order67LowerFloors.propagate(
        {(10, 37): 101, (10, 38): 110, (10, 39): 119, (11, 47): 168,
         (12, 51): 178, (12, 58): 261})[11]
    expected = [100, 109, 119, 128, 139, 149, 159, 170, 180, 191, 203, 216, 229]
    assert [floors11[i] for i in range(40, 53)] == expected
    assert [Terminal.T11[i] for i in range(40, 53)] == expected
    assert Terminal.tangent(53, 26, 100) == 218502
    assert Host.fee(13, 4, 30, 100, 1) == (874008, 874008)

    e, m, chain = json.loads(gzip.decompress((host / "Prices.json.gz").read_bytes()))[1]
    (cap, nxt, entries), = chain
    assert (e, m, cap, nxt) == (28, 1, 22, -37621)
    prices = {freeze(label): w for label, w in entries}
    assert len(prices) == len(entries) == 597 and "B" not in prices
    columns = Host.columns(1, 1378, 510, 22)
    eq = next(columns)
    fixed = "A M Y e D x T u ext".split()
    assert fixed == Extract.FIXED and set(fixed) <= eq
    labels = fixed + [k for k in prices if k in eq and k not in fixed]
    assert len(labels) == 351
    labels += [k for k in prices if k not in eq]
    ids = {k: i for i, k in enumerate(labels + ["B"])}
    rows = [[k, "eq" if k in eq else "ge", prices[k]] for k in labels]
    rows.append(["B", "objective", 10**13])
    payload = (json.dumps(rows, separators=(",", ":")) + "\n").encode()
    assert sha256(payload).hexdigest() == generated["mixed22.json"]
    block = data.decode().split("def mixed22 : Card :=")[1].split("⟩")[0]
    packed, witness = (int(x, 16) for x in re.findall(r"0x[0-9a-f]+", block))
    for i, k in enumerate(labels):
        assert ((packed >> (64*i)) % (2**64)) - 2**63 == prices[k]
    assert packed >> (64*597) == 0
    # Source order is the order of entries within Prices[1][2][0][2].
    seen = Counter()
    for index, (tag, col) in enumerate(columns):
        if index == 12959:
            break
        seen[tag] += 1
    assert seen == {"private": 12898, "vertex": 61}
    assert index == 12959 and tag == "vertex" and col["Y"] == 1 and col["link", 13, 4] == 9
    original = {k: j for j, k in enumerate(prices)}
    terms = [(original[k], ids[k], x) for k, x in col.items() if k in prices and x]
    assert terms == [(345, 2, 1), (346, 350, -4), (350, 5, 4), (596, 596, 96),
                     (586, 586, -52), (359, 359, 104), (208, 217, 4), (145, 154, 9),
                     (557, 557, 605992)]
    assert labels[557] == ("root", 13, 4, 100) and prices[labels[557]] == -7329918824398
    assert Extract.encode([(i, x) for _, i, x in terms]) == witness
    decoded = [0] * 598
    while witness:
        decoded[witness % 1024] += (witness // 1024) % 2**22 - 2**20
        witness //= 2**32
    assert decoded == [col.get(k, 0) for k in labels + ["B"]]
    assert sum(row[2] * x for row, x in zip(rows, decoded, strict=True)) == -290560
    print("Y(13,4) column", index, "source/projected/value", terms)
    print("Confirmed all prices and entries, mixed22.json", sha256(payload).hexdigest())


def audit(output):
    text = (HERE / "Consumer.lean").read_text(encoding="utf-8")
    names = re.findall(r"^#print axioms (\S+)$", text, re.M)
    reports = re.findall(
        r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])$",
        output, re.M)
    assert "mixed_support" in names and "Tests.collision" in names
    assert [name for name, _ in reports] == ["Erdos151.Order67.Host38." + n for n in names]
    counts = Counter()
    for name, report in reports:
        used = {s.strip() for s in report.split(",") if s.strip()}
        assert used <= ALLOWED, (name, used - ALLOWED)
        counts[tuple(sorted(used))] += 1
    print(len(reports), "transitive axiom reports", dict(counts))


def main():
    start = perf_counter()
    version = subprocess.check_output([LEAN, "--version"], text=True)
    assert "version 4.33.1," in version and PIN in version
    print(version.strip())
    manifest = json.loads((HERE.parent / "build/dependency_manifest.json").read_bytes())
    assert manifest["toolchain"]["lean_commit"] == PIN
    formal = manifest["formal_conjectures"]
    assert formal["revision"] == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
    assert formal["packages"]["mathlib"] == "0df444a360eaa60ab8c11dca51a86af692955474"
    check_sources()
    with TemporaryDirectory(prefix="order67-host38-") as tmp:
        out = Path(tmp).resolve()
        env = dict(os.environ, LEAN_PATH=str(out))
        for folder, names in MODULES.items():
            package = Path("order67_lean") / folder
            (out / package).mkdir(parents=True)
            for name in names.split():
                t = perf_counter()
                src = package / (name + ".lean")
                cmd = [LEAN, "-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true",
                       "--root=" + str(ROOT)]
                if name != "Consumer":
                    cmd += ["-o", str(out / src.with_suffix(".olean"))]
                run = subprocess.run([*cmd, str(src)], cwd=ROOT, env=env, encoding="utf-8",
                                     stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                print(f"{src} {perf_counter()-t:.3f} s", flush=True)
                if run.stdout:
                    print(run.stdout, end="")
                if run.returncode:
                    sys.exit(run.returncode)
                if name == "Consumer":
                    audit(run.stdout)
    print(f"Total {perf_counter()-start:.3f} s")


if __name__ == "__main__":
    main()
