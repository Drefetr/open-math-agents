#!/usr/bin/env python3
"""Check the frozen proof plan and arithmetic inclusions, without compiling or writing."""
import argparse
import copy
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

sys.dont_write_bytecode = True
import evidence as ev
from evidence import require

# Independent interface contract. An edge means AND. Alternatives have their own
# roots, not optional dependencies. Changing the proof plan requires review here.
PLAN = """
T67 COMP COLOUR REDUCE RANGE SHORT
COMP
HDEF
LABEL
KEEP LABEL
COLOUR KEEP HDEF
CAP
OPT
REDUCE CAP ADAPT03 COLOUR
CORE CAP LABEL
LIVE CORE
N21 CORE
SOUND CERT04
L25
RAM
LINK
RANK CORE LINK
P65 LINK RANK SOUND
PRIVATE KEEP RAM SOUND
LOCAL13 P65 PRIVATE RANK SOUND
N27 LOCAL13 N21 LIVE
DENS LINK RANK SOUND
PATH RANK LINK SOUND DENS
GLOW LIVE KEEP RAM
L29 L25 GLOW SOUND N21
L30 GLOW DENS SOUND
L32 GLOW DENS SOUND PATH
L33 L29 N27 L30 PATH L32
RANGE L33 REDUCE N27 CORE
M125 LOCAL13 RANK PRIVATE
C27 PRIVATE LIVE SOUND
N28 N27 M125 C27 LIVE
SPAN P65 PRIVATE LINK RANK
GREEDY N28 SPAN PATH LIVE DENS
PROFILE LIVE KEEP RANK DENS RAM PRIVATE
WIDE PROFILE SOUND PATH
H33 PROFILE SOUND PATH DENS
FIX
A2 FIX PROFILE SOUND
H34 A2 SOUND
A5 PROFILE SOUND
PROJECT WIDE GREEDY A2 A5 H34
ENDGRAPH PROFILE FIX LINK RAM PRIVATE
H35 ENDGRAPH PATH SOUND A2 M125
STAR LINK P65 PRIVATE RANK PATH
H36 ENDGRAPH STAR SOUND M125 PATH
H37 ENDGRAPH STAR SOUND M125 PATH
STEP126 STAR SPAN P65 RANK SOUND
H38 ENDGRAPH STEP126 SOUND BRIDGE38 HOST04 C27 M125
H39
H39INPUT ENDGRAPH SPAN SOUND C27 M125
H39LOW H39INPUT STEP126
H39HIGH H39INPUT SOUND
CASE39 H39 H39LOW H39HIGH
SHORT N28 H33 PROJECT H35 H36 H37 H38 CASE39
N24 N21 PRIVATE LINK SOUND
L31OLD GLOW DENS N24 SOUND
OLDGAP
BOOT N24 OLDGAP CORE LOCAL13 SOUND
FULL BOOT M125 WIDE A2 A5 SOUND
H40 FULL ENDGRAPH SOUND
HIST COMP COLOUR L29 L30 L31OLD L32 N24 BOOT FULL H33 H34 H35 H36 H37 H38 CASE39 H40 OPT CAP
ABSGAP
ABS ABSGAP COMP COLOUR REDUCE RANGE SHORT
OTHER
STEP T67 OTHER
REST
ALL STEP REST
HOST03
ADAPT03 HOST03 LABEL
CERT04
HOST04 CERT04
BRIDGE38 ENDGRAPH
"""
REQUIRED = {name: set(inputs) for name, *inputs in
            (line.split() for line in PLAN.strip().splitlines())}
PINS = dict(tip=ev.TIP, build=ev.BASE, comparison=ev.COMPARISON, r17=ev.R17,
            host=ev.HOST, manuscript=ev.MANUSCRIPT, cert=ev.CERT)
ROOTS = ["T67", "HIST", "ABS", "ALL"]
STATUSES = {"checked_lean", "source_only", "conditional_lemma", "external_replay",
            "written_argument", "open_obligation"}
# Only the separate consumers recorded by the two sibling packages at their
# exact Git pins. No kernel run by this script. Do not infer project adapters.
REVIEWED = {"HOST03": "host", "CERT04": "cert", "HOST04": "cert"}

# Do not allow a changed conclusion or a different statement under an old report.
REPORTS = {
    "HOST03": "e0b947132dd6ca3195309bb0b5dfca76669fbeb1ee46e27f200022dc3468f637",
    "CERT04": "d68f77c40303bf669eb6228b789f0652170e54caac741a2b8e06d42f9c0beaea",
    "HOST04": "f43b8524d1c9bd5e75489b0870d93d3e3fd875c8426f44f1d85fef0e37259750"
}


def source(ref):
    require(set(ref) == {"path", "revision", "reference"}, "missing source fields")
    path, rev, needle = ref["path"], ref["revision"], ref["reference"]
    require(path and not Path(path).is_absolute() and ".." not in Path(path).parts
            and needle.strip(), f"invalid source {path}")
    try:
        if rev == "audit":
            target = (ev.ROOT / path).resolve()
            require(target.parent == ev.HERE, "source outside audit")
            raw = target.read_bytes()
        else:
            require(rev in PINS, f"unknown revision {rev}")
            raw = ev.blob(path, PINS[rev])
    except (OSError, subprocess.CalledProcessError) as exc:
        raise ValueError(f"absent source {rev}:{path}") from exc
    require(needle.encode() in raw, f"absent reference {rev}:{path} {needle!r}")


def validate(data, inspect=True):
    require(data["schema"] == 1 and data["revisions"] == PINS and data["targets"] == ROOTS,
            "schema, source pins or required targets changed")
    nodes = {n["id"]: n for n in data["nodes"]}
    require(len(nodes) == len(data["nodes"]), "duplicate ID")
    require(set(ROOTS) <= nodes.keys(), "missing target")
    for k, n in nodes.items():
        require(set(n) == {"id", "dependencies", "status", "owner", "hypotheses",
                           "conclusion", "outstanding", "sources"}, f"schema {k}")
        require(n["status"] in STATUSES and n["sources"] and all(
            isinstance(n[x], str) and n[x].strip()
            for x in ("id", "owner", "hypotheses", "conclusion", "outstanding")), f"metadata {k}")
        edges = n["dependencies"]
        require(isinstance(edges, list) and len(edges) == len(set(edges)), f"dependencies {k}")
        require(set(edges) <= nodes.keys(), f"missing ID at {k}: {sorted(set(edges)-nodes.keys())}")
    done, stack = {}, []

    def visit(k):
        require(k not in stack, "cycle: " + " -> ".join(stack + [k]))
        if k not in done:
            stack.append(k)
            reachable = {k}
            for child in nodes[k]["dependencies"]:
                reachable.update(visit(child))
            stack.pop()
            done[k] = reachable
        return done[k]

    reached = set().union(*(visit(k) for k in ROOTS))
    require(reached == nodes.keys(), f"unreachable claims: {sorted(nodes.keys()-reached)}")
    require(nodes.keys() == REQUIRED.keys(), "missing or unregistered claim")
    for k, n in nodes.items():
        require(set(n["dependencies"]) == REQUIRED[k], f"premise contract {k}")
        if n["status"] == "checked_lean":
            require(done[k] <= REVIEWED.keys(), f"unresolved premise or unreviewed proof at {k}")
            require(all(r["revision"] == REVIEWED[k] for r in n["sources"])
                    and any("Consumer." in r["path"] for r in n["sources"]),
                    f"missing checked report {k}")
            require(sha256(json.dumps(n, sort_keys=True).encode()).hexdigest() == REPORTS[k],
                    f"checked statement changed {k}")
        else:
            require(k not in REVIEWED, f"reviewed status changed {k}")
        if inspect:
            for ref in n["sources"]:
                source(ref)
    return nodes, done


def fixtures(data):
    # Discard each independent in-memory fixture immediately. No checkout mutations.
    tests = [
        ("missing ID", lambda d: d["CORE"]["dependencies"].append("NOT_A_CLAIM")),
        ("cycle", lambda d: d["LIVE"]["dependencies"].append("N27")),
        ("unreachable", lambda d: d["CASE39"]["dependencies"].remove("H39")),
        # All IDs remain reachable through other parents in this test.
        ("premise contract", lambda d: d["H39LOW"]["dependencies"].remove("H39INPUT")),
        ("unresolved premise", lambda d: d["CASE39"].update(status="checked_lean")),
        ("checked statement changed", lambda d: d["HOST04"].update(conclusion="Unconditional H38")),
        ("absent reference", lambda d: d["T67"]["sources"][0].update(reference="NO_SUCH_DECL")),
        ("absent source", lambda d: d["T67"]["sources"][0].update(
            revision="audit", path="order67_lean/audit/nonexistent.fixture")),
    ]
    for expected, change in tests:
        test = copy.deepcopy(data)
        change({n["id"]: n for n in test["nodes"]})
        try:
            validate(test, inspect=expected.startswith("absent"))
        except ValueError as exc:
            require(expected in str(exc), f"wrong failure for {expected}: {exc}")
        else:
            raise ValueError(f"silent acceptance: {expected}")
        print("Fixture rejected:", expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ledger", type=Path, default=ev.HERE / "ledger.json")
    parser.add_argument("--formal", type=Path, help="Formal Conjectures Git checkout at the pin")
    parser.add_argument("--upstream", type=Path, help="OMA Git checkout containing the H4.R1 revision")
    parser.add_argument("--strict", action="store_true", help="exit 2 when T67 has any open premise")
    args = parser.parse_args()
    data = json.loads(args.ledger.read_text(encoding="utf8"))
    nodes, reach = validate(data)
    print("Ledger:", len(nodes), "claims,", sum(map(len, REQUIRED.values())), "edges,",
          sum(len(n["sources"]) for n in nodes.values()), "source references")
    fixtures(data)
    ev.provenance(args.formal)
    ev.scope(args.upstream)
    ev.exterior()
    ev.masks()
    print("PASS: structure, pinned references, import counts and arithmetic inclusions")
    print("No kernel checks here. No graph coverage inferred. Sibling consumer reports: HOST03 CERT04 HOST04.")
    for root in ROOTS:
        gaps = reach[root] - REVIEWED.keys()
        leaves = {k for k in gaps if not REQUIRED[k] & gaps}
        print(root, "OPEN" if gaps else "CLOSED", len(gaps), "unresolved, leaves:",
              " ".join(sorted(leaves)))
    print("T67 local open obligations (including non-leaves):",
          " ".join(sorted(k for k in reach["T67"] if nodes[k]["status"] == "open_obligation")))
    print("H39 remains open in Lean. Historical fallback also requires OLDGAP.")
    return 2 if args.strict and reach["T67"] - REVIEWED.keys() else 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, KeyError, TypeError, OSError, subprocess.CalledProcessError) as e:
        sys.exit(f"FAIL: {e}. Check the frozen Git objects and Round 17 bundle per README.")
