"""Audit signed projections. Run from order67_unified_interval.

Read Cuts.csv.gz beside this script, or pass its path. Write only changed
transport IDs to stdout. The three decimal masks give bits to remove from
Paired3's Xmask, reverseXmask and sumMask, respectively. Use transport
as the unique join key. ID labels the original graph record.

Every true pair appears in both imported side masks and its sum appears
in sumMask for the same route. Project this necessary relation after the
two full-key cuts. This can keep extra pairs. No extension to common
support, t0, z or a graph is asserted. Keep z0mask and t0mask unchanged.
"""
import csv
import gzip
import hashlib
from functools import lru_cache
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Enable assertions")
KEY = "H a E D e j".split()
WINDOW = (1 << 81) - (1 << 67)


def rows(name, digest):
    path = Path("integration") / name
    assert hashlib.sha256(path.read_bytes()).hexdigest() == digest
    with gzip.open(path, "rt", newline="") as f:
        yield from csv.DictReader(f)


def key(row, reverse=False):
    cols = ["reverseH", "a", "E", "reverseD", "e"] if reverse else KEY[:5]
    return (*[int(row[k]) for k in cols], int(row.get("j", "1")))


def cuts(path):
    expected = {key(r): int(r["near"]) << 67 for r in rows(
        "round4/Reduced.csv.gz",
        "a1cdc8217b37ba43587d5a8f5b38d7ac86cebb12a2832192a4cf15c81bef241e")}
    assert len(expected) == 35415
    result = {}
    with gzip.open(path, "rt", newline="") as f:
        for row in csv.DictReader(f):
            k = key(row)
            x, y = int(row["input_Xmask"]), int(row["retained_Xmask"])
            assert x == expected.pop(k) and 0 <= y and not y & ~x
            result[k] = x, x ^ y
    assert not expected
    return result


@lru_cache(None)
def project(left, right, total):
    L = R = S = 0
    while left:
        x = (left & -left).bit_length() - 1
        left ^= 1 << x
        ys = right & (total >> x)
        if ys:
            L |= 1 << x
            R |= ys
            S |= ys << x
    return L, R, S


def main(path):
    data = cuts(path)
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow("transport id removed_Xmask removed_reverseXmask removed_sumMask".split())
    seen, ids, changed_ids = set(), set(), set()
    before, after, changed = [0]*3, [0]*3, [0]*3
    routes = 0
    for row in rows("round3/v3/Paired3.csv.gz",
                    "c87dd429c7700e31f7b18025cd862ef1118fd627b2025add6fdaec925f120ee8"):
        tr, i = int(row["transport"]), int(row["id"])
        assert tr not in seen
        seen.add(tr)
        ids.add(i)
        old = tuple(int(row[k], 0) for k in ("Xmask", "reverseXmask", "sumMask"))
        x, y, s = old
        assert project(x, y, s) == old
        a, dx = data[key(row)]
        b, dy = data[key(row, True)]
        assert not (x & WINDOW & ~a or y & WINDOW & ~b)
        new = project(x & ~dx, y & ~dy, s)
        assert not (new[0] | new[1]) & WINDOW
        assert all(new)  # No signed route disappears on these inputs.
        diff = tuple(o ^ n for o, n in zip(old, new))
        for j in range(3):
            assert not new[j] & ~old[j]
            before[j] += old[j].bit_count()
            after[j] += new[j].bit_count()
            changed[j] += bool(diff[j])
        if any(diff):
            routes += 1
            changed_ids.add(i)
            writer.writerow((tr, i, *diff))
    assert (len(seen), len(ids)) == (53860, 92)
    print("Signed routes", len(seen), "IDs", len(ids), "changed", routes,
          "on", len(changed_ids), "IDs", file=sys.stderr)
    print("Plus, minus, sum bits", before, "to", after, "on", changed,
          "routes respectively", file=sys.stderr)


if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("Cuts.csv.gz"))
