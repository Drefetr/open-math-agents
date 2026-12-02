"""Necessary high-projection replay for six X, sole C, one R and one S."""

from collections import Counter
from itertools import combinations, combinations_with_replacement
import json

from Order67TerminalScreen import ALL, vertices


X = tuple(range(6))
XM = (1 << len(X)) - 1
C, R, S = 6, 7, 8
TENS = tuple(range(9, 14))
GENERICS = ALL ^ XM
LEFT = (1, 2, 3, 4, C, S)
RIGHT = (0, 5, R, *TENS)
ROOT = sum(1 << v for v in LEFT)
GRADE = (10,) * 6 + (11, 9, 9) + (10,) * 5
PAIRS = tuple(sum(1 << v for v in row) for row in combinations(RIGHT, 2))
C_CHOICES = tuple(sum(1 << v for v in row) for row in combinations(RIGHT, 5))
TEN_SPOKES = (5, 6, 7)


def optional_edges(base):
    pairs = [(v, w) for v, w in combinations(TENS, 2) if not (base[v] & base[w])]
    for flags in range(1 << len(pairs)):
        adj = base.copy()
        for index in vertices(flags):
            v, w = pairs[index]
            adj[v] |= 1 << w
            adj[w] |= 1 << v
        labels = tuple(b - row.bit_count() for b, row in zip(GRADE, adj))
        if all(labels[v] in TEN_SPOKES for v in TENS):
            yield adj, labels


def cuts():
    for first in combinations_with_replacement(PAIRS, 4):
        degrees = [sum(bool(row & (1 << v)) for row in first) for v in RIGHT]
        if max(degrees) > 2:
            continue
        twice = sum(1 << v for v, count in zip(RIGHT, degrees) if count == 0)
        once = sum(1 << v for v, count in zip(RIGHT, degrees) if count == 1)
        for c_edges in C_CHOICES:
            if twice & ~c_edges or c_edges & ~(twice | once):
                continue
            s_edges = twice | (once & ~c_edges)
            assert s_edges.bit_count() == 3
            adj = [0] * 14
            for v, row in zip(LEFT, (*first, c_edges, s_edges)):
                adj[v] = row
                for w in vertices(row):
                    adj[w] |= 1 << v
            yield adj


def independent(adj, support):
    return all(not (adj[v] & support) for v in vertices(support))


def canonical_columns(adj, root):
    # Choose a lexicographically maximal binary cut under independent row and
    # column permutations. Sorting chosen-X rows and outside grade-ten columns
    # in the same lexicographic direction is necessary at that maximum.
    left = tuple(vertices(root))
    keys = [tuple(bool(adj[v] & (1 << w)) for w in left)
            for v in TENS if not root & (1 << v)]
    return all(a >= b for a, b in zip(keys, keys[1:]))


def supports(adj, labels, mark, root=ROOT, narrow=1 << R, allow_five=False):
    old = adj[mark]
    pool = ALL & ~(1 << mark)
    for v in vertices(old):
        pool &= ~adj[v]
    pool &= ~old
    for entrants in combinations(vertices(pool), 4):
        selected = old | sum(1 << v for v in entrants)
        if mark == 0 and selected != root:
            continue
        if not independent(adj, selected):
            continue
        width = (selected & XM).bit_count()
        if width not in ((2, 3, 4, 5) if allow_five else (2, 3, 4)):
            continue
        if selected & narrow and width != 3:
            continue
        d = sum(8 - labels[v] for v in vertices(selected))
        surplus = sum(GRADE[v] for v in vertices(selected)) - 60
        if d > 4 or surplus < 0:
            continue
        cross = [(adj[v] & selected).bit_count()
                 for v in vertices(ALL & ~(selected | (1 << mark)))]
        shortage = sum(max(0, 2 - q) for q in cross)
        excess = sum(max(0, q - 2) for q in cross)
        allowance = min(4 - d - shortage, surplus - excess)
        if allowance >= 0:
            yield selected


def main():
    counts = Counter()
    for cut in cuts():
        counts['cuts'] += 1
        if not canonical_columns(cut, ROOT):
            continue
        counts['canonical'] += 1
        for adj, labels in optional_edges(cut):
            counts['typed'] += 1
            domains = [tuple(supports(adj, labels, mark)) for mark in X]
            if not all(domains):
                continue
            counts['local'] += 1
    expected = {"cuts": 84560, "canonical": 1619, "typed": 16437}
    if counts != expected:
        raise ValueError(f"Expected {expected}, found {dict(counts)}")
    print(json.dumps(dict(counts), sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
