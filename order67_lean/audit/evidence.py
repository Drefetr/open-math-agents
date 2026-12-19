"""Exact, read-only cross-checks for the order-67 proof ledger. No Lean invocation."""
import ast
from collections import defaultdict
from csv import DictReader
from gzip import decompress
from hashlib import sha256
from io import BytesIO, StringIO
from itertools import combinations_with_replacement
from pathlib import Path
import json
import os
import subprocess
import tarfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TIP = "ccec556ccccc8a97c5959b612277de6b773c6dda"
MANUSCRIPT = "bd9c7a0ac9577257973b29418b2b5f2ba8caedf6"
CERT = "e7c4798da4f158a6c5b6b55aa72b9a7f86573c89"
HOST = "ffdf9d65a5fc162fb5ead5e88f34303a2ec76d5c"
BASE = "5e293561975f2316af44f4aab2c2822dc96a08ac"
R17 = "1a9cb153674c52b2dcffd1f548fa3be8e15a7915"
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
UI = "order67_unified_interval/"
BY = UI + "by_high/"
R5 = UI + "integration/round5/"
CT = UI + "critical_transfer/"
ENV = dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_OPTIONAL_LOCKS="0",
           GIT_NO_REPLACE_OBJECTS="1", GIT_TERMINAL_PROMPT="0")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def git(*args, repo=ROOT):
    return subprocess.check_output(["git", *args], env=ENV, cwd=repo)


def blob(path, rev=TIP, repo=ROOT):
    return git("cat-file", "blob", f"{rev}:{path}", repo=repo)


def digest(data):
    return sha256(data).hexdigest()


def provenance(formal=None):
    bundle = blob(UI+"manuscript/Round17.bundle", MANUSCRIPT)
    require(digest(bundle) ==
            "40f4d4383b309541c848a2dc6fa685e81a624d9d88e6b16fd5b5a3ccf8b0ff6b",
            "historical bundle changed")
    require((R17+" HEAD").encode() in bundle.split(b"\n\n", 1)[0].splitlines(),
            "wrong bundle tip")
    require(git("merge-base", TIP, R17).decode().strip() == BASE, "unexpected fork point")
    require(git("rev-parse", R17 + "^{tree}").decode().strip() ==
            "51f00032b23becff5c595409803d18bf2cb5866d", "unexpected Round 17 tree")
    print("History: recovered Round 17", R17, "fork", BASE)
    meta = json.loads(blob("order67_lean/build/dependency_manifest.json"))
    require(meta["repository"]["tested_source_revision"] == BASE and
            meta["formal_conjectures"]["revision"] == FC and
            meta["formal_conjectures"]["packages"]["mathlib"] == MATHLIB and
            meta["toolchain"]["lean_version"] == "4.33.1", "manifest pins differ")
    if formal:
        data = blob("FormalConjectures/ErdosProblems/151.lean", FC, formal)
        require(digest(data) == "0a4ab4edfe859fa1b344cb23bd15a4d17a72cc837b032497e0948b61d0a9c108"
                and b"noncomputable def H " in data and b"variants.cliqueFree_four" in data,
                "Formal Conjectures declaration changed")
        require(blob("lean-toolchain", FC, formal).strip() == b"leanprover/lean4:v4.33.1",
                "wrong Lean pin")
        actual = json.loads(blob("lake-manifest.json", FC, formal))["packages"]
        require({p["name"]: p["rev"] for p in actual} == meta["formal_conjectures"]["packages"],
                "package mismatch")
        print("External Git: Formal Conjectures 151, toolchain and all package pins match")
    else:
        print("External Git: skipped (use --formal PATH to verify upstream blobs)")
    archive = meta["archive"]
    raw = blob(archive["name"], BASE)
    require(digest(raw) == archive["sha256"] ==
            "7e1bed369bb64b6ff6f81d9460dd2f38dce62817f47c8e7fd8fbb9351781119c",
            "reduction archive mismatch")
    members = {}
    with tarfile.open(fileobj=BytesIO(raw), mode="r:gz") as tf:
        for item in tf:
            if item.name in archive["members"]:
                require(item.isfile() and item.name not in members, "bad archive member")
                members[item.name] = tf.extractfile(item).read()
    require({k: digest(v) for k, v in members.items()} == archive["members"] and
            len(members) == 4, "reduction digest mismatch")
    # Reproduce the pinned snapshot's IMPORT/EXTERNAL traversal. Never run the driver.
    import re
    driver = blob("Order67G11Rebuild.py", BASE)
    require(digest(driver) == "34ccf84bed78826337a7eb60ae74c0f828443ce3b0d981d2aecd569a7b7b4a28",
            "review frozen snapshot routine")
    pattern = re.compile(r"(?m)^(?:public )?import\s+([\w.«»]+)")
    external = {"Mathlib", "Lean", "Init", "Std", "Batteries", "Aesop", "Qq", "FormalConjectures"}
    deps = {}
    with subprocess.Popen(["git", "cat-file", "--batch"], cwd=ROOT, env=ENV,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as batch:
        def read(module):
            path = module.replace(".", "/") + ".lean"
            if path in members:
                return members[path]
            batch.stdin.write(f"{BASE}:{path}\n".encode())
            batch.stdin.flush()
            header = batch.stdout.readline().split()
            require(len(header) == 3 and header[1] == b"blob", "missing frozen source " + path)
            data = batch.stdout.read(int(header[-1]))
            require(batch.stdout.read(1) == b"\n", "truncated source " + path)
            return data

        def closure(name):
            seen, stack = set(), set()

            def visit(m):
                require(m not in stack, "import cycle " + m)
                if m in seen:
                    return
                stack.add(m)
                if m not in deps:
                    deps[m] = [x for x in pattern.findall(read(m).decode("utf-8-sig"))
                               if x.split(".")[0] not in external]
                for d in deps[m]:
                    visit(d)
                stack.remove(m)
                seen.add(m)

            visit(name)
            return seen

        try:
            narrow = closure("Order67G11TwentyFive")
            broad = closure("Order67G11Audit")
            for name, nodes, count in [("Order67G11TwentyFive", narrow, 724),
                                       ("Order67G11Audit", broad, 966)]:
                require(len(nodes) == count == meta["snapshot_counts"][name]["sources"]
                        and sum(m.startswith("OMAReductions.") for m in nodes) == 4, name)
            require("Order67G11FrontierReduction" in broad - narrow, "failure scope")
            print("Static imports at", BASE, "narrow", len(narrow), "broad", len(broad),
                  "shared", len(narrow & broad), "FrontierReduction broad only")
            print("Other static closures:", " ".join(f"{n}={len(closure(n))}" for n in
                  ("Order67Reduction", "Order67G11Colour", "Order67G11CoreFacts",
                   "Order67LinkTrimming")))
        finally:
            batch.stdin.close()


def exterior():
    # The 41 selected vertices need not exhaust the exterior. Only the contact
    # capacity, private-group caps and common-root improvement are tested here.
    special = {8: [21], 9: [18, 26, 30], 10: [24, 30, 33, 35], 11: [22, 26]}
    extra = {(9, 11): 3, (10, 6): 3, (10, 5): 5}
    # Even before restricting neighbour degrees, d=13 gives z=0, P+r5<=13.
    require(82 - 13 > 5 * 13, "degree 13")
    stats = []
    for d, zmax in enumerate([17, 13, 8, 5, 2, 0], 8):
        allowed = []
        for deg in combinations_with_replacement(range(8, 13), d):
            s = sum(deg) - 8*d
            slots = [min(14-d, 13-p) for p in deg]
            for z in range(zmax+1):
                p = sum(slots)
                if zmax-z < len(special.get(d, [])):
                    p = min(p, special[d][zmax-z])
                if (d, z) in extra:
                    p = min(p, sum(min(x, 3) for x in slots) + extra[d, z])
                if (d, z) == (12, 2):
                    p = min(p, 22)
                q = 41-z
                if max(q, 2*q-p) <= 5*d-s:
                    break
            else:
                continue
            u, v, w = (deg.count(i) for i in (10, 11, 12))
            require((d != 9 or s != 15 or v+w == 0) and
                    (d != 10 or s != 13 or not v+w or u+2*v+3*w <= 3) and
                    (d != 11 or s+v+2*w <= 12) and
                    d*(d-8)-s >= 13*(d-8)-19, f"transport {deg}")
            allowed.append(s)
        stats.append((len(allowed), max(allowed, default=-1)))
    require(stats == [(231, 15), (218, 15), (158, 13), (104, 12), (12, 4), (0, -1)], "41-set caps")
    data = json.loads(blob(CT + "round13/Prices.json", R17))
    price = {tuple(k): val for *k, val in data}
    require(len(data) == len(price) == 649 and price[-1, 0, 0, 0] == 7426554
            and price.get((-2, 0, 0, 1), 0) == 0 and price[-3, 0, 0, 1] == 27834010,
            "Round 13 constants")
    for n in range(1, 27):
        require((8*n + 19*n//13)//2 <= 123 and n*price[-1, 0, 0, 0] > 0, "order transfer")
        for h in range(21, 68-n):
            require(0 <= 41-min(h, 41) <= min(20, 67-h-n), "exterior availability")
    print("41-set arithmetic (count,max) for d=8..13:", stats, "M<=123")


def rows(path, rev=TIP):
    raw = blob(path, rev)
    if path.endswith(".gz"):
        raw = decompress(raw)
    for r in DictReader(StringIO(raw.decode("ascii"))):
        key = tuple(int(r[x]) for x in ("H", "a", "E", "D", "e", "j"))
        yield key, r


def read_masks(path, column="Xmask", rev=TIP):
    out = {}
    for k, row in rows(path, rev):
        mask = int(row[column])
        require(k not in out and mask >= 0, f"invalid key/mask {path} {k}")
        out[k] = mask
    return {k: v for k, v in out.items() if v}


def sizes(table):
    return len(table), sum(x.bit_count() for x in table.values())


def masks():
    original = CT + "round17/After.csv.gz"
    require(blob(original, R17) == blob(BY + "H39/Round17.csv.gz"), "Round 17 copy differs")
    require(blob(CT+"round17/Populations.csv", R17) == blob(BY+"H39/Populations.csv"),
            "population copy differs")
    data = read_masks(original, rev=R17)
    base = read_masks(R5+"Records.csv.gz", "retained_Xmask")
    update = read_masks(R5+"update/Reduced.csv.gz")
    decisions = dict()
    for k, row in rows(R5+"update/Decisions.csv.gz"):
        require(k not in decisions and int(row["input_Xmask"]) == base[k], f"input {k}")
        decisions[k] = row
    require(base.keys() == decisions.keys(), "missing input rows")
    # Re-form projections at the same key. A missing partial-domain rule is identity.
    contacts, common = defaultdict(int), defaultdict(int)
    for k, r in rows(R5+"update/Refinements.csv.gz"):
        a, b, z = (int(r[x]) for x in ("input_Xmask", "fixed_Xmask", "retained_Xmask"))
        require(0 <= z and not (z & ~b or b & ~a or a & ~base[k]), "refinement subset")
        if int(r["S"]) == -1:
            contacts[k] |= z
        else:
            require(k[0] == 35, "wrong complete placement")
            common[k] |= z
    a2 = read_masks(UI+"inactive_recurrence/round5/Records.csv", "retained_Xmask")

    def admissible(k):
        h, a, E, _, _, j = k
        return 34 <= h <= 39 and 1 <= j <= a-27 and (a-j+1 > 31 or E >= 20+8*(j-1))

    def restrict(d):
        return {k: x for k, x in d.items() if admissible(k)}

    # Test the fallback without the order-28 strengthening as well.
    def weaker(k):
        h, a, E, _, _, j = k
        return (34 <= h <= 39 and 1 <= j <= a-27 and
                E >= 18 + 8*(j-1) + 2*int(29 <= a-j+1 <= 31))

    wide = {}
    selected = {}
    for k, mask in base.items():
        if not weaker(k) and not admissible(k):
            continue
        h, a, E, D, e, j = k
        if h == 34:
            keep, col = a2.get(k, 0), "A2_mask"
        elif h == 35:
            keep, col = common[k], "common35_mask"
        else:
            in_domain = D-e <= 11 and 67-h-a <= 2
            require((k in contacts) == in_domain, f"partial domain {k}")
            keep, col = contacts.get(k, mask), "contacts_mask"
        require(keep == int(decisions[k][col]) and not keep & ~mask, f"bad join {k}")
        if keep and weaker(k):
            wide[k] = keep
        if keep and admissible(k):
            selected[k] = keep
    for source in (data, update):
        require(wide == {k: v for k, v in source.items() if weaker(k)}, "fallback equality")
    require(sizes(wide) == (9645, 88311), "fallback size")
    print("Without order-28 strengthening: verified matching keys and bits", *sizes(wide))
    require(selected == restrict(update) == restrict(data), "restricted mask equality failed")
    require(sizes(selected) == (8640, 76099), "restricted size")
    for h in range(34, 40):
        for a in range(28, 68-h):
            for j in range(1, a-26):
                for n in range(28, a-j+2):
                    # Number of vertices lost to reach the last witness. Any
                    # loss larger than one adds at least six to that step.
                    drops = 8*(j-1) + (6 if n < a-j+1 else 0)
                    floor = 20 if n in (29,30,31) else 18
                    require(drops+floor >= 18+8*(j-1)+2*int(29<=a-j+1<=31),
                            "weak greedy")
                    if a-j+1 <= 31:
                        require(drops+(24 if n==28 else floor) >= 20+8*(j-1), "greedy")
    require(all(8*s-s*(s-1) >= (8 if s==1 else 14) for s in range(1, 6))
            and 64*29 > 102*18 and 64*28 > 102*16, "drop increments")
    print("Restricted Round 5 single-column join = update = Round 17:", *sizes(selected))
    print("h  Round17 keys/bits   restricted keys/bits   residual bits")
    for h in range(35, 41):
        source = {k: x for k, x in data.items() if k[0] == h}
        remaining = source.copy()
        parts = ["", "active28/", "overlap/", "spanning/"] if h == 38 else [""]
        for part in parts:
            name = "Removals.csv" if h == 37 else "Removed.csv" + (".gz" if h == 38 else "")
            for k, r in rows(BY + f"H{h}/" + part + name):
                col = {35: "removed_Xmask", 40: "Xmask"}.get(h, "removed_mask")
                bits = int(r[col])
                require(k in remaining and bits > 0 and not bits & ~remaining[k],
                        f"overlap/foreign bit {k}")
                remaining[k] ^= bits
        require(source and not any(remaining.values()), f"uncovered h={h}")
        print(h, "%5d/%-6d" % sizes(source), "       %5d/%-6d" % sizes(restrict(source)),
              "             0")
    checkpoints = [read_masks(BY+f"H39/Through{i}.csv") for i in (125, 126)]
    for i, d in zip((125, 126), checkpoints):
        require(all(k[0] == 39 and k[1] == 28 and k[5] == 1 and
                    i < 112+k[2]//2 <= 112+k[4]//2 <= 129 and
                    not x & ~data[k] for k, x in d.items()), "H39 scope")
    require([sizes(d) for d in checkpoints] == [(142, 1394), (78, 702)]
            and checkpoints[1] == {k: x for k, x in checkpoints[0].items() if k[2] >= 30},
            "H39 checkpoints")
    print("H39 partition verified: 24439 -> 1394 -> 702 -> 0 (accounting only)")


STEP_REV = "689759c36d868b5480108d7dc4ff445b7875745e"
STEP_PATH = "reductions/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R3.H4.R1.lean"
COMPARISON = "d9995555a61d1c5cf8ebc093d3e559b0aa1556c7"


def comparison_floors():
    # Parse constants, never execute another project's proof or search programs.
    def assignment(path, name):
        module = ast.parse(blob(path))
        return next(x.value for x in module.body if isinstance(x, ast.Assign)
                    and getattr(x.targets[0], "id", None) == name)

    path = UI+"integration/deletion.py"
    ordinary = ast.literal_eval(assignment(path, "BASE"))
    overlay = assignment(path, "OVERLAP")
    replacement = ast.literal_eval(overlay.left.right)
    require(replacement == (178,190,201,213,225,237,250,261), "overlap constants")
    current = ordinary[1:11] + replacement + ordinary[19:]
    other = ast.literal_eval(assignment(UI+"active_contacts/deletion_rows.py", "F12"))
    a5 = assignment(R5+"update/A5.py", "T12").args[0]
    require(len(current) == 26 and current == other == ast.literal_eval(a5.args[0])
            and ast.literal_eval(a5.args[1]) == 41, "triangle-free floors")
    print("Comparison floors 41..66: F12, A5 T12 and overlap constants agree")


def scope(upstream):
    comparison_floors()
    if upstream:
        step = blob(STEP_PATH, STEP_REV, upstream)
        require(digest(step) == "ef930473a87d9cfd3e7bcddb5c25f39e9e40185c96f6fc49d2b254a2725fe423"
                and b"def H2 : Prop" in step, "registered step mismatch")
        print("External Git: registered H4.R1.H2 reduction matches", STEP_REV)
    else:
        print("External Git: registered reduction skipped (use --upstream PATH)")
    require(blob(BY+"H39/Residual.csv", COMPARISON) == blob(BY+"H39/Through125.csv"),
            "comparison checkpoint changed")
    require(blob(R5+"update/Reduced.csv.gz", R17) == blob(R5+"update/Reduced.csv.gz"),
            "repaired transfer changed masks")
    for rev in (R17, TIP):
        require(not git("ls-tree", "-r", "--name-only", rev, "order67_three", "order67_exclude43"),
                "reassess the historical missing dependencies")
    print("Comparison H39 residual = Through125. Round 5 masks unchanged across repair.")
    print("Missing in both Git trees: order67_three/ and order67_exclude43/ (historical)")
