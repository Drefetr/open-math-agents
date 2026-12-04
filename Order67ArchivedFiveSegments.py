"""Recreate the checked snapshot modules from an archived DIMACS/LRAT pair.

The corresponding Data module supplies the same trace and initial ID list.
The Lean replay verifies each emitted snapshot and each RUP step independently.
Run with a case label (Db or E3), the DIMACS path, the binary LRAT path, and
an output directory; output can be compared byte-for-byte with the modules.
"""

import argparse
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent / "order67_one_isolate_h5_pilot"))
from export import lrat_actions  # noqa: E402


def numbers(text):
    return [int(n) for n in re.findall(r"-?\d+", text)]


def literal_list(row):
    return "[" + ", ".join(f"({abs(n)}, {str(n > 0).lower()})" for n in row) + "]"


def emit(label, cnf_path, lrat_path, out):
    rows = []
    for line in cnf_path.read_text(encoding="ascii").splitlines():
        if not line or line[0] in "cp":
            continue
        values = [int(x) for x in line.split()]
        if not values or values[-1] != 0 or 0 in values[:-1]:
            raise ValueError("Expected one terminated DIMACS clause per line")
        rows.append(values[:-1])

    actions = list(lrat_actions(lrat_path.read_bytes()))
    if not actions or not actions[-1].startswith(".addEmpty"):
        raise ValueError("Expected a final empty-clause RUP action")
    referenced = {
        i
        for action in actions
        if not action.startswith(".del")
        for i in numbers(action.split("#[")[-1])
        if i <= len(rows)
    }
    db = [(i, rows[i - 1]) for i in sorted(referenced)]
    actions.pop()
    namespace = f"Erdos151.Order67.ArchivedFive{label}Formula"
    out.mkdir(parents=True, exist_ok=True)
    for chunk_index, start in enumerate(range(0, len(actions), 6), 1):
        for action in actions[start : start + 6]:
            if action.startswith(".del"):
                deleted = set(numbers(action))
                db = [entry for entry in db if entry[0] not in deleted]
                continue
            match = re.fullmatch(r"\.addRup (\d+) #\[(.*?)\] #\[(.*?)\]", action)
            if not match:
                raise ValueError(f"Unsupported action: {action}")
            db.insert(0, (int(match[1]), numbers(match[2])))

        i = chunk_index
        previous = (
            f"Order67ArchivedFive{label}Data"
            if i == 1
            else f"Order67ArchivedFive{label}Segment{i - 1:02}"
        )
        snapshot = ",\n".join(f"  ({key}, {literal_list(row)})" for key, row in db)
        closing = "]\n\n" if label == "Db" else "\n]\n\n"
        text = (
            f"import {previous}\n\nnamespace {namespace}\n\n"
            "open Std.Sat Std.Tactic.BVDecide.LRAT "
            "Erdos151.Order67.ArchivedFiveSegmentReplay\n\n"
            f"def snapshot{i:02} : DB := [\n{snapshot}{closing}"
            "set_option maxRecDepth 16384 in\nset_option maxHeartbeats 0 in\n"
            f"theorem segment{i:02}_checked : replayPrefix snapshot{i - 1:02} "
            f"traceChunk{i:02} = some snapshot{i:02} := by\n  decide +kernel\n\n"
            f"end {namespace}\n"
        )
        (out / f"Order67ArchivedFive{label}Segment{i:02}.lean").write_text(
            text, encoding="utf-8", newline="\n"
        )
    print(f"{label}: {len(rows)} clauses, {len(referenced)} initial IDs, {i} segments")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("label", choices=("Db", "E3"))
    parser.add_argument("cnf", type=Path)
    parser.add_argument("lrat", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    emit(args.label, args.cnf, args.lrat, args.output)
