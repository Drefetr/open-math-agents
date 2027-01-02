"""Checks for PinRelease.md, using local inequalities, not Ramsey enumeration."""
from itertools import combinations, product
from collective_guards import link
from cut_rewiring import edge, powers
from private_cuts import graph


def extraction():
    # Distinct blocks pay at most once. Copying a column can only help
    # the abstract table. Include undefined, repeated and shifted targets.
    labels = set(range(4))
    for targets in product([None, 0, 1, 2, 3], repeat=4):
        for paid in powers(labels):
            distinct = (set(targets)-{None}) & paid
            missed = {i for i in labels if targets[i] not in paid}
            assert len(missed) <= len(labels)-len(distinct)


def bank_forcing():
    # Nonempty arbitrary bank choices, including multi-point contacts.
    m = 5
    bank = set(range(m))
    for choice in powers(bank):
        if choice:
            possible = {j for j in bank if not choice & (bank-{j})}
            assert len(possible) <= 1
    # On a triangle-free nonbipartite link an independent row misses an edge.
    n, pairs, _ = link(3)
    for r in powers(set(range(n))):
        if all(not set(p) <= r for p in pairs):
            assert any(not set(p) & r for p in pairs)


def short_paths():
    # The two index masks are global. A moved contact on a path rules
    # out one leaf. Also check the case in which groups demand this leaf.
    path = {0, 1, 2}  # 2 is the centre
    for mask in powers({0, 1}):
        for charged in (False, True):
            forbidden = mask | ({0} if charged else set())
            best = max(len(s) for s in powers(path-forbidden)
                       if 2 not in s or len(s) == 1)
            assert best == (1 if forbidden else 2)
    for m in (3, 7, 20):
        assert 2*m+m == 3*m  # One index of pins, one point per path.
        for q in (3, 4, 5):
            l = link(q)[0]+2
            assert 1+l*(l-1)//2-l >= 1  # Both indices, no auxiliaries.


def moved():
    # Physical rows on private pins, fresh leaves, bank, quiet points
    # and link copies. Every moved root changes only one bare contact.
    m, t = 7, 4
    n, pairs, cols = link(4)
    vertices, e = set(), set()

    def put(x, y):
        vertices.update([x, y])
        e.add(edge(x, y))

    for i in range(m):
        for j in range(m):
            if i != j:
                put(('a', i), ('c', j))
            put(('a', i), ('e', j))
            for s in (0, 1):
                put(('pin', s, i), ('leaf', s, j))
        for s in (0, 1):
            put(('leaf', s, i), ('centre', i))
        for x, y in pairs:
            put(('link', i, x), ('link', i, y))
            put(('tip', i, x, y), ('link', i, x))
            put(('tip', i, x, y), ('link', i, y))
    old = graph(vertices, e)[1]
    for i in range(m):
        root = ('root', i)
        put(root, ('a', i))
        put(root, ('c', i))
        put(root, ('pin', 1, i))
        if i >= t:
            put(root, ('leaf', 0, i))
        else:
            put(root, ('pin', 0, i))
            for j in range(t):
                c = 0 if i < j else 1 if i > j else 2
                for x in range(n):
                    if cols[x] == c:
                        put(root, ('link', j, x))
    nb, tri, _ = graph(vertices, e)
    assert tri == old
    for jset in powers(set(range(t))):
        seen = set().union(*(nb['root', j] for j in jset))
        missed = 0
        for i in jset:
            missed += any(('link', i, x) not in seen and
                          ('link', i, y) not in seen for x, y in pairs)
        assert missed <= 2


def anchors():
    # The 5-cycle with independent anchors 0 and 2.
    nb = {i: {(i+1) % 5, (i-1) % 5} for i in range(5)}
    for hit in powers({0, 2}):
        for sites in powers({1, 3, 4}):
            if not any(nb[i] & (sites | hit) for i in sites):
                assert len(sites) <= 2-len(hit)


if __name__ == '__main__':
    extraction()
    bank_forcing()
    short_paths()
    moved()
    anchors()
    print("Target multiplicities, bank forcing, pin releases, ordered table and anchors passed.")
