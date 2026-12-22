"""Necessary CS-root high census for six X, one passive, and mixed R/S."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
import json

from Order67TerminalScreen import ALL, vertices


X = tuple(range(6))
XM = (1 << len(X)) - 1
C, R, S = 6, 7, 8
ACTIVE = tuple(range(9, 13))
Q = 13
USED = (1 << Q) - 1 - XM
LEFT = (1, 2, 3, 4, C, S)
RIGHT = (0, 5, R, *ACTIVE)
ROOT = sum(1 << v for v in LEFT)
PAIRS = tuple(sum(1 << v for v in row) for row in combinations(RIGHT, 2))
C_CHOICES = tuple(sum(1 << v for v in row) for row in combinations(RIGHT, 4))
BASELINE = { (10, 7): 4, (10, 6): -1, (10, 5): -5, (11, 6): 4,
             (9, 7): -1, (9, 6): -6 }
TYPE_BY_HIGH = {
    3: ((10, 7),),
    4: ((10, 6),),
    5: ((10, 5), (11, 6)),
}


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
            assert s_edges.bit_count() == 2
            adj = [0] * 14
            rows = (*first, c_edges | (1 << Q), s_edges | (1 << Q))
            for v, row in zip(LEFT, rows):
                adj[v] = row
                for w in vertices(row):
                    adj[w] |= 1 << v
            yield adj


def canonical(cut):
    columns = [tuple(bool(cut[v] & (1 << w)) for w in LEFT) for v in ACTIVE]
    return all(a >= b for a, b in zip(columns, columns[1:]))


def completions(cut):
    pairs = [(v, w) for v, w in combinations((*ACTIVE, Q), 2)
             if not (cut[v] & cut[w])]
    for subset in range(1 << len(pairs)):
        adj = cut.copy()
        for index in vertices(subset):
            v, w = pairs[index]
            if adj[v] & adj[w]:
                break
            adj[v] |= 1 << w
            adj[w] |= 1 << v
        else:
            h = tuple(row.bit_count() for row in adj)
            domains = tuple(TYPE_BY_HIGH.get(h[v], ()) for v in ACTIVE)
            if not all(domains):
                continue
            passive = tuple(c for c in range(8) if 6 <= h[Q] + c <= 10 or
                            (h[Q], c) in ((5, 6), (6, 5)))
            if not passive:
                continue
            for names in product(*domains):
                if not any(grade == 11 for grade, _ in names):
                    continue  # Mixed R/S cannot have a sole C.
                profile = ((10, 8),) * 6 + ((11, 6), (9, 7), (9, 6)) + names
                grades = tuple(v[0] for v in profile)
                low = tuple(v[1] for v in profile)
                yield tuple(adj), grades, low


def rows(adj, grades, low, mark):
    old = adj[mark]
    pool = ((1 << Q) - 1) & ~(old | 1 << mark)
    for v in vertices(old):
        pool &= ~adj[v]
    for extra in combinations(vertices(pool), 4):
        support = old | sum(1 << v for v in extra)
        if mark == 0 and support != ROOT:
            continue
        if any(adj[v] & support for v in vertices(support)):
            continue
        width = (support & XM).bit_count()
        if not 2 <= width <= 4:
            continue
        grade = sum(grades[v] for v in vertices(support))
        deficit = sum(8 - low[v] for v in vertices(support))
        if grade < 60 or deficit > 4:
            continue
        cross = tuple((adj[v] & support).bit_count()
                      for v in vertices(ALL & ~(support | 1 << mark)))
        shortage = sum(max(0, 2 - q) for q in cross)
        excess = sum(max(0, q - 2) for q in cross)
        allowance = min(4 - deficit - shortage, grade - 60 - excess)
        if allowance < 0:
            continue
        yield support


def main():
    counts = Counter()
    for cut in cuts():
        counts["cuts"] += 1
        if not canonical(cut):
            continue
        counts["canonical"] += 1
        for adj, grades, low in completions(cut):
            counts["typed"] += 1
            if all(next(rows(adj, grades, low, mark), None) is not None for mark in X):
                counts["local"] += 1
    expected = {"cuts": 15645, "canonical": 1067, "typed": 3536}
    if counts != expected:
        raise ValueError(f"Expected {expected}, found {dict(counts)}")
    print(json.dumps(dict(counts), sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
