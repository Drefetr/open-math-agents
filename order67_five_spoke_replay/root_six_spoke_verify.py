"""Verify the nine typed residues of the no-X six-spoke thirteen.

Each root support has zero low-excess budget. At mark 6 every permitted
terminal requires more bare entrants in that support than deleted lows.
"""

import json
import sys


SIZE = 14
ALL = (1 << SIZE) - 1
MARK = 6
FLOOR = {9: 52, 10: 63, 11: 74, 12: 84, 13: 95}
EXPECTED_OPTIONS = (1, 2, 3, 1, 1, 7, 7, 1, 15)


def vertices(mask):
    return [v for v in range(SIZE) if mask & (1 << v)]


def check(record):
    adj = record["adjacency"]
    spokes = record["c"]
    root = record["selected"]
    order, retained = record["order"], record["retained"]
    assert order == 13 and retained == 4
    assert len(adj) == len(spokes) == SIZE
    assert all(type(mask) is int and 0 <= mask <= ALL for mask in adj)
    assert all(type(c) is int and 0 <= c <= 8 for c in spokes)
    assert type(root) is int and 0 <= root <= ALL
    for v, row in enumerate(adj):
        assert not row & (1 << v)
        for w in vertices(row):
            assert adj[w] & (1 << v) and not adj[w] & row

    degree = [row.bit_count() for row in adj]
    grade = [h + c for h, c in zip(degree, spokes)]
    assert (grade[0], spokes[0]) == (11, 6)
    assert (grade[MARK], spokes[MARK]) == (9, 8)
    assert all(6 <= b <= 11 and b + c <= 17 and (b != 11 or c == 6)
               for b, c in zip(grade, spokes))
    assert not root & 1 and not adj[0] & ~root and root.bit_count() == 9
    assert root & (1 << MARK) and not adj[0] & (1 << MARK)
    root_vertices = vertices(root)
    assert not any(adj[v] & root for v in root_vertices)

    root_crossing = [(row & root).bit_count() for row in adj]
    root_excess = sum(max(0, root_crossing[v] - 2) for v in vertices(ALL ^ root ^ 1))
    root_excess += root_crossing[0] + retained - 2
    root_raw = sum(grade[v] for v in root_vertices) + 5 * (order - len(root_vertices))
    assert root_raw - root_excess == FLOOR[order]

    # A vertex with eight low spokes has no extra ordinary low neighbor.
    # The A=(10,7) and C=(11,6) types are pure under the no-X envelope.
    low_good = sum(1 << v for v in range(SIZE)
                   if spokes[v] == 8 or (grade[v], spokes[v]) in {(10, 7), (11, 6)})
    options = 0
    for support in range(ALL + 1):
        if support & (1 << MARK):
            continue
        chosen = vertices(support)
        if any(adj[v] & support for v in chosen):
            continue
        omitted = vertices(ALL ^ support ^ (1 << MARK))
        crossing = [(row & support).bit_count() for row in adj]
        excess = sum(max(0, crossing[v] - 2) for v in omitted)
        shortage = sum(max(0, 2 - crossing[v]) for v in omitted)
        deficit = sum(8 - spokes[v] for v in chosen)
        high_sum = sum(grade[v] for v in chosen)
        lost = degree[MARK] - crossing[MARK]
        t = len(chosen)
        for n in range(max(9, grade[MARK] + lost, t), 14):
            moves = n - grade[MARK]
            r = max(0, spokes[MARK] - moves + lost)
            if t > degree[MARK] + 2 * moves - lost or t + r > n:
                continue
            centered = max(0, crossing[MARK] + r - 2)
            raw = high_sum + 5 * (n - t) - excess - centered
            packed = 5 * n + 28 + t - r - deficit - shortage
            if min(raw, packed) < FLOOR[n]:
                continue

            entrants = support & ~adj[MARK]
            assert moves > 0 and lost == 0 and entrants.bit_count() == 2 * moves
            # Each move removes one distinct original low. A removed low
            # already sees MARK bare, so two root-support entrants assigned
            # to that same low would exceed the root's zero excess budget.
            assert (entrants & root & low_good).bit_count() > moves
            options += 1
    return options


def main():
    if not __debug__:
        raise RuntimeError("Projection verification requires Python assertions.")
    records = json.load(sys.stdin)
    assert isinstance(records, list) and len(records) == len(EXPECTED_OPTIONS)
    assert tuple(check(record) for record in records) == EXPECTED_OPTIONS
    print(json.dumps({"verified": len(records), "terminal": len(records)}))

if __name__ == "__main__":
    main()
