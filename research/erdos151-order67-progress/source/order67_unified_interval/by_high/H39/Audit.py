"""Independent audit of H39 tables. This checks accounting, not graph lemmas."""
import csv
import gzip
import hashlib
from collections import Counter, defaultdict
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O")

HERE = Path(__file__).resolve().parent
INPUT = HERE / "Round17.csv.gz"
SOURCE_SHA = "306697cf17ff448cacfc17aded7ed00839643169dd35890c640f5e6d0bcdb0d6"
# Canonical lines H,a,E,D,e,j,X,decision sorted by integer key then X.
# This also catches exchanges of interior bits preserving all reported totals.
DECISION_SHA = "c3fadb71366af149fbe3ca46a428e0be4c3f33d319018d6d2404510beed62909"
STEP126_SHA = "f224274fdb131b5ce3ab6192d1141887145c33fe3ce794437c1ea2403231ef03"
STEP125_SHA = "da00f5a17b95d999e8ae5ab882b388347e6b840a1d02e9f56bb324206eda414d"
PRIOR_SHA = "9cc8bee45efeb15e9245d8a89c9bd2cb07372c61f181062152f0cd75db3a9254"
KEY = "H,a,E,D,e,j"
PROFILE = KEY + ",Xmask,Xmin,Xmax,near"


def read(path, schema, compressed=False):
    opener = gzip.open if compressed else open
    with opener(path, "rt", encoding="ascii", newline="") as stream:
        rows = csv.reader(stream, strict=True)
        cols = schema.split(",")
        assert next(rows) == cols, path
        for line, row in enumerate(rows, 2):
            assert len(row) == len(cols), (path, line)
            if compressed and int(row[0]) != 39:
                continue
            numbers = row[:-1] if cols[-1] == "certificate" else row
            assert all(str(int(v)) == v and int(v) >= 0 for v in numbers), (path, line)
            yield tuple(map(int, numbers)) + tuple(row[len(numbers):])


def expand(mask):
    assert 0 < mask < 2 ** (4 * 39 + 1)
    return {x for x, bit in enumerate(reversed(format(mask, "b"))) if bit == "1"}


def profiles(path, compressed=False):
    result = {}
    for row in read(path, PROFILE, compressed):
        key = row[:6]
        H, a, E, D, e, j = key
        assert H == 39 and a in (27, 28) and 1 <= j <= a - 26
        assert E % 2 == e % 2 == 0 and E <= e <= D <= 5 * a
        assert key not in result, key
        xs = expand(row[6])
        near = sum(2 ** (x - 67) for x in xs if 67 <= x <= 80)
        assert row[7:] == (min(xs), max(xs), near), key
        result[key] = xs
    return result


def counts(rows):
    return (len({k[:4] for k in rows}), len({k[:3] for k in rows}),
            len(rows), sum(map(len, rows.values())))


def main():
    assert hashlib.sha256(INPUT.read_bytes()).hexdigest() == SOURCE_SHA
    source = profiles(INPUT, True)
    live = profiles(HERE / "Residual.csv")
    assert counts(source) == (333, 15, 1707, 24439)
    assert counts(live) == (0, 0, 0, 0)
    checkpoint = profiles(HERE / "Through125.csv")
    assert counts(checkpoint) == (64, 4, 142, 1394)
    assert Counter((a, j) for _, a, _, _, _, j in source) == {
        (27, 1): 41, (28, 1): 1657, (28, 2): 9}

    decisions = {}
    removed = defaultdict(dict)
    for row in read(HERE / "Removed.csv", KEY + ",removed_mask,certificate"):
        key, mask, name = row[:6], row[6], row[7]
        assert key in source and key not in removed[name], (key, name)
        _, a, E, _, e, j = key
        if a == 27:
            assert name == "C27"
        elif j == 2:
            assert E == e == 42 and name == "H39-E125"
        elif E < 24:
            assert name == "H39-M"
        elif name in ("H39-M124", "H39-M125", "H39-M126"):
            assert name == f"H39-M{112+E//2}" and E in (24,26,28)
        elif name.startswith("H39-Y"):
            assert 30 <= E <= e <= 34 and name == f"H39-Y{112+e//2}"
        else:
            assert name in ("H39-HW", "H39-P")
        removed[name][key] = expand(mask)
    expected = {"C27": (41, 338), "H39-E125": (9, 76), "H39-M": (759, 11898),
                "H39-HW": (424, 4112), "H39-P": (472, 3988),
                "H39-M124": (119, 1575), "H39-M125": (89, 1058),
                "H39-M126": (64, 692), "H39-Y127": (18, 202),
                "H39-Y128": (30, 272), "H39-Y129": (30, 228)}
    assert {k: counts(v)[2:] for k, v in removed.items()} == expected
    for label, table in [("live", live), *removed.items()]:
        for k, xs in table.items():
            for x in xs:
                pair = (*k, x)
                assert pair not in decisions, (pair, label)
                decisions[pair] = label
    assert set(decisions) == {(*k, x) for k, xs in source.items() for x in xs}
    assert sum(checkpoint[k] != source[k] for k in checkpoint) == 142
    after126 = removed["H39-Y127"] | removed["H39-Y128"] | removed["H39-Y129"]
    assert counts(after126) == (43, 3, 78, 702)
    assert after126 == profiles(HERE / "Through126.csv")
    assert checkpoint == after126 | removed["H39-M126"]
    assert {(a,112+E//2,112+e//2,j) for _,a,E,_,e,j in after126} == {
        (28,u,i,1) for u in range(127,130) for i in range(u,130)}
    assert Counter(112+key[2]//2 for key,xs in checkpoint.items() for x in xs) == {
        126:692,127:414,128:212,129:76}
    first = checkpoint | removed["H39-M125"]
    prior = first | removed["H39-M124"]
    assert counts(first) == (89, 5, 231, 2452)
    assert counts(prior) == (119, 6, 350, 4027)
    historical = hashlib.sha256()
    step126 = hashlib.sha256()
    step125 = hashlib.sha256()
    audit = hashlib.sha256()
    for pair, label in sorted(decisions.items()):
        audit.update((",".join(map(str, (*pair, label))) + "\n").encode("ascii"))
        stage = "live" if label.startswith("H39-Y") else label
        step126.update((",".join(map(str, (*pair, stage))) + "\n").encode("ascii"))
        if stage == "H39-M126":
            stage = "live"
        step125.update((",".join(map(str, (*pair, stage))) + "\n").encode("ascii"))
        old = "live" if stage in ("H39-M124", "H39-M125") else stage
        historical.update((",".join(map(str, (*pair, old))) + "\n").encode("ascii"))
    assert historical.hexdigest() == PRIOR_SHA
    assert step126.hexdigest() == STEP126_SHA
    assert step125.hexdigest() == STEP125_SHA
    assert audit.hexdigest() == DECISION_SHA

    # Aggregate the individual surviving pairs independently of the stored extrema.
    grouped = defaultdict(list)
    for (_, a, E, D, e, j, x), decision in decisions.items():
        if decision == "live":
            grouped[a, (8 * a + E) // 2, (8 * a + e) // 2, j].append((D, x))
    assert not grouped
    schema = "a,U,I,j,records,pairs,Xmin,Xmax"
    report = list(read(HERE / "Groups.csv", schema))
    assert not report
    print("H39 accounting verified", counts(source), "->", counts(live))
    print(len(report), "groups,", len(decisions), "unique decisions")
    print("Remaining detailed records:", len(live))
    print("Remaining record/X pairs:  ", counts(live)[3])


if __name__ == "__main__":
    main()
