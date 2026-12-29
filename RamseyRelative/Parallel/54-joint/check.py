"""Exhaustive checks of the two finite replacements and the four link tables.

No extremal graph, Ramsey number, solver or search transcript is an input.
The attached rows are tested by their indices, allowing every possible
incidence pattern of the old independent set with those rows.
"""

from collections import Counter
from itertools import combinations
from pathlib import Path


def powerset(vertices):
    for size in range(len(vertices) + 1):
        for part in combinations(sorted(vertices), size):
            yield frozenset(part)


def digits(word):
    return frozenset(map(int, word))


def edges(words):
    return {digits(word) for word in words.split()}


def verify_sites(rows, edge_set, gain):
    vertices = frozenset(range(len(rows)))
    assert all(len(e) == 2 and e <= vertices for e in edge_set)
    for triangle in combinations(vertices, 3):
        assert not all(frozenset(e) in edge_set for e in combinations(triangle, 2))
    for x, y in edge_set:
        assert rows[x] is None or rows[x] != rows[y]

    counts = Counter()
    maxima = {}
    for chosen in powerset(vertices):
        if any(e <= chosen for e in edge_set):
            continue
        counts[len(chosen)] += 1
        labels = {rows[x] for x in chosen} - {None}
        # For every subset of old rows hit by the exterior, record how
        # many sites can still be selected.
        for hit in powerset(set(rows) - {None} - labels):
            maxima[hit] = max(maxima.get(hit, 0), len(chosen))

    assert len(maxima) == 2 ** len(set(rows) - {None})
    for hit, size in maxima.items():
        assert size <= 3 + gain(hit), (hit, size)
    print(len(rows), "sites", len(edge_set), "edges", len(maxima), "patterns",
          "independent counts", [counts[i] for i in range(max(counts) + 1)])


def fifteen():
    # Rows 0,1,2,3 denote U,V,R,S. The two four-sets start at 7 and 11.
    graph = edges("05 52 23 36 60 14")
    for index, word in enumerate("01 024 345 156 012 34 135 246".split(), 7):
        graph.update(frozenset((index, x)) for x in digits(word))
    for i, j in ("01", "03", "12", "20", "31"):
        graph.add(frozenset((7 + int(i), 11 + int(j))))

    def gain(hit):
        if {0, 1} <= hit:
            return 0
        if {0, 1} & hit or {2, 3} <= hit:
            return 1
        return 2

    verify_sites([2] * 3 + [3] * 3 + [None] + [0] * 4 + [1] * 4, graph, gain)


def sixteen():
    # Blocks of four are u, v, a, b. Row labels 2..5 are the four R_i.
    graph = set()

    def add(x, y):
        graph.add(frozenset((x, y)))

    for i in range(4):
        add(i, (i + 1) % 4)
        add(4 + i, 4 + (i + 2) % 4)
        add(i, 4 + i)
        add(8 + i, 12 + (i + 2) % 4)
        for j in (8 + i, 12 + i):
            add(j, i)
            add(j, 4 + (i - 1) % 4)
            add(j, 4 + (i - 2) % 4)

    def gain(hit):
        if {0, 1} <= hit:
            return 0
        if {0, 1} & hit:
            return 1
        return 1 + len({2, 3, 4, 5} - hit)

    verify_sites([2, 3, 4, 5, 5, 2, 3, 4] + [0] * 4 + [1] * 4, graph, gain)


def links():
    # Read the actual table in section 5. Check both orientations by
    # verifying the displayed sign exchanges and enumerating both sets.
    text = Path(__file__).with_name("README.md").read_text(encoding="utf8")
    table = text.split("| Type | $E$ | $O$ | Row 1 | Row 2 |")[1]
    lines = table.strip().splitlines()[1:5]
    permutations = ("056781234", "01326745", "23014657", "23014657")
    expected = [(4, 8, 12, 8), (3, 2, 1, 2), (3, 2, 1, 2), (4, 12, 20, 11)]
    for line, perm, target in zip(lines, permutations, expected, strict=True):
        name, left, right, first, second = map(str.strip, line.strip("|").split("|"))
        vertices = set(range(len(perm)))
        assert digits(perm) == vertices
        e, o = edges(left), edges(right)
        assert len(e) == len(o) == 5 and not e & o
        assert all(len(pair) == 2 and pair <= vertices for pair in e | o)

        def flip(group):
            return frozenset(int(perm[i]) for i in group)

        assert {flip(pair) for pair in e} == o and {flip(pair) for pair in o} == e
        x, y = digits(first), digits(second)
        assert x | y <= vertices and not x & y
        for retained, omitted, rows in [(e, o, (x, y)), (o, e, (flip(x), flip(y)))]:
            missing = set()
            for row in rows:
                assert not any(pair <= row for pair in retained)
                miss = {pair for pair in omitted if not pair & row}
                assert len(miss) == 1
                missing.update(miss)
            assert len(missing) == 2

            covers = [a for a in powerset(vertices) if all(a & p for p in omitted)]
            q = min(map(len, covers))
            minima = [a for a in covers if len(a) == q]
            swaps = [a ^ b for a, b in combinations(minima, 2) if len(a ^ b) == 2]
            assert all(s in omitted for s in swaps)
            # Enumerate actual assignments after each deletion, then project
            # the minimum-size choices back to the original support.
            realized = set()
            for t in vertices:
                solutions = [a for a in powerset(vertices - {t})
                             if not any(p <= a for p in retained)
                             and all(t in p or p & a for p in omitted)]
                assert solutions
                realized.update(a | {t} for a in solutions if len(a) == q - 1)
            assert realized <= set(minima)
            assert (q, len(minima), len(swaps), len(realized)) == target
            if name == "Long matching":
                exception = digits("0147")
                assert set(minima) - realized == {exception if retained == e else flip(exception)}
        print(name, "both signs", *target)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimization")
    fifteen()
    sixteen()
    links()
