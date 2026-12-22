"""Extract the retained H32 parameters, check the published log and test coverage.

Run with --write to refresh the generated fragment of Cases.lean in place.
The standard run is read-only and requires the checked-in fragment to match.
This is a data audit. No price or graph conclusion depends on Python in Lean.
"""
import argparse
from collections import Counter
import hashlib
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DATA = ROOT / "order67_lower33"
PINS = {
    DATA / "SHA256SUMS": "c369eb208344fba26f34eb80b9a8607bf9ff121b283691fe5f6599d6784cd0ea",
    DATA / "Cases.json": "a3dabbd89108f122d411a733f6908d0db58f63de77a338636662d53eba24c1e0",
    DATA / "Replay.txt": "5cf9faed39bad352877e4e203f782cedc145da37fdb391ba28dc83fb6de70d91",
    DATA / "Check33.py": "54c4a96c9d729d02196a46a33b3ff5e4f78db86616cf8da2d1290123ce0d2728",
    ROOT / "order67_lean/lower33/Lower33.lean":
        "8f0553b915ab6f686f1cc0dc8338cac2fd2bae10d6ae3a034f370f14ab974544",
}
IDS = (33, 34, 35, *range(39, 51))
START = "-- BEGIN cases.py\n"
END = "-- END cases.py\n"


def tuples():
    for e in (18, 20):
        for t in range(27, 36):
            if e == 18 and 29 <= t <= 31:
                continue
            for d in range(e, e + 8):
                for p in range(max(1, t-d), t - (d+4)//5 + 1):
                    yield e, t, d, p


def fits(case, point):
    e, t, _, p = point
    j, bot, top, lower, upper, _, level = case
    return j == e and bot <= t <= top and lower <= p <= upper and level == -1


def audit(cases):
    log = (DATA / "Replay.txt").read_text(encoding="utf8").splitlines()
    columns = 0
    for i in (*IDS, 36):
        e, b, t, n, u, mode, level = cases[i]
        assert level == -1 and 1 <= n <= u <= 35 and 24 <= b <= t <= 35
        assert mode in ("parity", "slack", "plain")
        assert mode != "parity" or (e//2) % 2 == 1
        header = " ".join(map(str, [i, *cases[i]])) + " "
        line, = [s for s in log if s.startswith(header)]
        if i in IDS:
            columns += int(line[len(header):].split()[0])
    assert columns == 505556
    assert Counter(cases[i][5] for i in IDS) == {"parity": 4, "plain": 2, "slack": 9}
    points = list(tuples())
    assert Counter(p[0] for p in points) == {18: 858, 20: 1394}
    assert len(set(points)) == len(points)
    hits = {point: [i for i in IDS if fits(cases[i], point)] for point in points}
    assert all(len(ids) == 1 for ids in hits.values())
    assert {ids[0] for ids in hits.values()} == set(IDS)
    overlap = [p for p in points if fits(cases[36], p)]
    assert len(overlap) == 28 and all(p[1] == 28 and hits[p] == [33] for p in overlap)
    # Removing the first row must break the first remaining admissible point.
    bad = next(p for p in points if not any(fits(cases[i], p) for i in IDS[1:]))
    assert bad == (18, 27, 18, 9)
    print(f"H32: 858 + 1394 unique tuples, {len(overlap)} in 36 all in 33, "
          f"first hole without 33 = {bad}, {columns} logged columns")


def fragment(cases):
    def row(i):
        e, b, t, n, u, mode, level = cases[i]
        return f"⟨{i}, {e}, {b}, {t}, {n}, {u}, .{mode}, {level}⟩"

    return ("def rows : List PriceCase :=\n  [" + ",\n   ".join(row(i) for i in IDS)
            + "]\n\ndef case36 : PriceCase := " + row(36) + "\n")


def audit_masks():
    """Reconstruct the first-fit witness indices also proved correct in Lean."""
    source = (HERE / "Masks.lean").read_text(encoding="utf8")
    patterns = [tuple(int(i) + 1 for i in row.split(","))
                for row in re.findall(r"=> \((\d,\d,\d,\d)\)", source)]
    assert len(patterns) == 14

    def compatible(r, s, e):
        return (r | s | e) == 7 and (r & s & e) == 0

    def fits(r, s, t, b, e, a, d):
        cost = r.bit_count() + s.bit_count() + t.bit_count() + 2 * b.bit_count()
        return (compatible(r, s, e) and compatible(r, b, a) and compatible(s, b, d)
                and (t ^ b) == 7 and cost <= 7 and cost + t.bit_count() <= 9)

    def pick(e, a, d):
        return next(i for i, p in enumerate(patterns) if fits(*p, e, a, d))

    masks = range(1, 8)
    table = [[[pick(e, a, d) for d in masks] for a in masks] for e in masks]
    supplied = source.split("private def choice", 1)[1].split(":=", 1)[1].split("private def pick", 1)[0]
    assert json.loads(supplied) == table
    print("Reconstructed 343 mask witnesses from 14 patterns")


def main():
    if not __debug__:
        raise SystemExit("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    for path, expected in PINS.items():
        assert hashlib.sha256(path.read_bytes()).hexdigest() == expected, path
    cases = dict(enumerate(json.loads((DATA / "Cases.json").read_text(encoding="utf8")), 1))
    audit(cases)
    audit_masks()
    target = HERE / "Cases.lean"
    before, rest = target.read_text(encoding="utf8").split(START)
    old, after = rest.split(END)
    new = fragment(cases)
    if args.write:
        target.write_text(before + START + new + END + after, encoding="utf8")
    elif old != new:
        raise SystemExit("Cases.lean mismatch, regenerate with cases.py --write")


if __name__ == "__main__":
    main()
