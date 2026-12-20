"""Regenerate LateBounds.lean from the same sources used by floor125/replay.py.

Pass the Round 17 history repository as the single argument. The optional
--matrix-dir may reuse the verified seeds and catalogue. The produced tree
is data. Its monotonicity is proved in Lean, while reproduction and file
equality are independent of the remaining universal CheckLedger obligation.
"""

import argparse
import importlib.util
from pathlib import Path
import tempfile

HERE = Path(__file__).resolve().parent
BASE = 1 << 20


def load_replay():
    path = HERE.parent / "floor125" / "replay.py"
    module = importlib.util.spec_from_file_location("round15_replay", path)
    replay = importlib.util.module_from_spec(module)
    module.loader.exec_module(replay)
    return replay


def decode(row):
    degree, *tokens = map(int, row.split())
    assert len(tokens) == degree and 8 <= degree <= 12
    entries = []
    for token in tokens:
        head, last = divmod(token, 100)
        other, common = divmod(head, BASE)
        supply, need = divmod(last, 10)
        key = ((degree - 8) * 5 + other) * BASE + common
        reverse = (other * 5 + degree - 8) * BASE + common
        entries.append((key, reverse, supply, need))
    return entries


def compute(raw):
    words = {}
    previous = None
    for phase in range(3):
        caps = {}
        with raw.open("rb") as stream:
            for row in stream:
                values = decode(row)
                if previous is not None and any(
                    previous.get(reverse, (0,) * 10)[supply] <= need
                    for _, reverse, supply, need in values
                ):
                    continue
                for key, _, supply, need in values:
                    if key not in caps:
                        caps[key] = [0] * 10
                    if caps[key][need] <= supply:
                        caps[key][need] = supply + 1
        for key, row in caps.items():
            for i in range(1, 10):
                row[i] = max(row[i], row[i - 1])
            words[key] = words.get(key, 0) + sum(
                x << (40 * phase + 4 * w) for w, x in enumerate(row)
            )
        previous = caps
    return words


def tree(items, depth=0):
    if not items:
        return ".empty"
    mid = len(items) // 2
    key, word = items[mid]
    left = tree(items[:mid], depth + 1)
    right = tree(items[mid + 1 :], depth + 1)
    indent = " " * (depth + 3)
    return f"(.node {key} 0x{word:x}\n{indent}{left} {right})"


def render(words):
    return (
        """import order67_lean.master.LateLookup

/-! The three reverse-supply bounds, indexed by (5a+b)·2^20+h.
Each word contains ten nibbles for each of three matching passes.
The low-degree part of the first pass also handles initial offers.
The monotonicity check is unconditional. -/
namespace Erdos151.Order67.Master.Joint

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def limits15 : CapsTree :=
"""
        + tree(sorted(words.items()))
        + """

theorem limits15_valid : limits15.valid = true := by decide +kernel

end Erdos151.Order67.Master.Joint
"""
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("history", type=Path)
    parser.add_argument("--matrix-dir", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    replay = load_replay()
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        replay.extract(args.history, out)
        seeds = replay.links(out, args.matrix_dir)
        matched = out / "matched"
        raw = replay.generate(out, 15, seeds, matched)
        replay.digest(matched, replay.MATCHED[15])
        words = compute(raw)
    assert len(words) == 2664 and len(set(words.values())) == 215
    text = render(words)
    path = HERE / "LateBounds.lean"
    if args.write:
        path.write_text(text)
    assert text == path.read_text()


if __name__ == "__main__":
    main()
