"""Independent checks for 109. Run with the staged Shared93.lean as argument."""
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import re
import sys


def adj(n, edges):
    a = [0] * n
    for i, j in edges:
        assert i != j
        a[i] |= 1 << j
        a[j] |= 1 << i
    return tuple(a)


def shared(t):
    # The matching description in 93 §1. In triple a, p(a,b) is
    # ordered by the smaller, then larger endpoint of the other edge.
    s = [4 + 3*a for a in range(t)]

    def p(a, b):
        assert a // 2 != b // 2
        return s[a] + 1 + b % 2

    edges = [(0, 1), (2, 3)]
    for a in range(t):
        edges.append((a, s[a]))
        for b in range(4):
            if a // 2 != b // 2:
                edges.extend([(a ^ 1, p(a, b)), (b, p(a, b))])
    for a, b in combinations(range(t), 2):
        if a ^ 1 == b:
            edges.append((s[a], s[b]))
            edges.extend((p(a, c), p(b, c ^ 1)) for c in range(4) if c not in (a, b))
        else:
            edges.extend([(s[a], p(b, a ^ 1)), (s[b], p(a, b ^ 1)), (p(a, b), p(b, a))])
    return adj(4 + 3*t, edges), [None]*4 + [i//3 for i in range(3*t)]


def twins(t):
    n = t + 1
    edges = [(i, j+n) for i in range(n) for j in range(n) if i != j or i == 0]
    return adj(2*n, edges), [None, *range(t)] * 2


def cyclic(t):
    edges = [(0, 1)]
    for i in range(1, t+1):
        for a in range(3):
            edges.append((a, 3*i+a))
            edges.extend((3*i+a, 3*j+(a+1) % 3) for j in range(i+1, t+1))
    return adj(3 + 3*t, edges), [None]*3 + [i//3 for i in range(3*t)]


def profile(sites, t, h):
    a, owner = sites
    assert all(owner.count(i) == h+1 for i in range(t))
    for i, j in combinations(range(len(a)), 2):
        if a[i] >> j & 1:
            assert not a[i] & a[j] and (owner[i] is None or owner[i] != owner[j])
    independent = Counter()
    for mask in range(1 << len(a)):
        used = set()
        for i, row in enumerate(a):
            if mask >> i & 1:
                if mask & row:
                    break
                if owner[i] is not None:
                    used.add(owner[i])
        else:
            assert mask.bit_count() <= len(used)+h
            independent[mask.bit_count()] += 1
    return [independent[k] for k in range(max(independent)+1)]


def profiles(source):
    # Independent checks of the two small colour calculations.
    cycle = {frozenset((i, (i+1) % 5)) for i in range(5)}
    for labels in combinations(range(5), 3):
        k = sum(frozenset(e) in cycle for e in combinations(labels, 2))
        assert 1 <= k <= 2
    shift = [(i+1) % 3 for i in range(3)]
    assert sorted(shift) == [0, 1, 2]
    assert all(i != j and shift[j] != j for i, j in enumerate(shift))
    print('Pentagon colour triples and cyclic shift checked')
    assert sha256(source.read_bytes()).hexdigest() == (
        "ea1227a91b7d35101d70d2c499bf0eac1937683fb3ac09b8ada3e43407531e7e")
    table = re.findall(r'^  \| (\d+) => \[([\d, ]+)\]$', source.read_text(), re.M)
    assert [int(i) for i, _ in table] == list(range(16))
    rows = [list(map(int, row.split(','))) for _, row in table]
    for i, row in enumerate(rows):
        assert row == sorted(set(row)) and i not in row
        assert all(i in rows[j] for j in row)
    for t in (3, 4):
        n = 4+3*t
        assert shared(t)[0] == tuple(sum(1 << j for j in row if j < n) for row in rows[:n])
        print('Shared93 sites', n, 'independent sets by size', profile(shared(t), t, 2))
    for t in range(6):
        profile(twins(t), t, 1)
        profile(cyclic(t), t, 2)
    print('Twin and cyclic profiles checked for 0 through 5 groups')


V = range(5)
full = 31
members = [[i for i in V if m >> i & 1] for m in range(32)]
subsets = [[k for k in range(32) if not k & ~m] for m in range(32)]


@cache
def outputs(old, rows):
    # Only the edges among survivors and the ordered rows affect new marks.
    # Reserve labels 0..4 for the survivors. Unused labels are isolated.
    t = len(rows)
    counts = []
    for build in [twins, cyclic] + ([shared] if t in (3, 4) else []):
        a, owner = build(t)
        edges = list(old)
        edges.extend((i+5, j+5) for i, j in combinations(range(len(a)), 2) if a[i] >> j & 1)
        for s, i in enumerate(owner):
            if i is not None:
                edges.extend((s+5, x) for x in members[rows[i]])
        graph = adj(5+len(a), edges)
        marked = [(x, y) for x, y in edges if graph[x] & graph[y]]
        assert all(min(x, y) < 5 for x, y in marked)
        counts.append(len(marked))
    return counts


def hosts():
    pairs = list(combinations(V, 2))
    counts = Counter()
    for code in range(1 << len(pairs)):
        edges = [edge for i, edge in enumerate(pairs) if code >> i & 1]
        triangles = [sum(1 << x for x in tri) for tri in combinations(V, 3)
                     if all(e in edges for e in combinations(tri, 2))]
        if any(all(e in edges for e in combinations(q, 2)) for q in combinations(V, 4)):
            continue
        counts['hosts'] += 1
        a = adj(5, edges)
        induced = [tuple((i, j) for i, j in edges if i in vs and j in vs) for vs in members]
        marked = {e for e in edges if any(e in induced[q] for q in triangles)}
        exterior = [len(marked.difference(es)) for es in induced]
        for P in range(32):
            if any(q & P == q for q in triangles):
                continue
            roots = members[P]
            witnesses = [a[i] & a[j] for i, j in induced[P]]
            for T in subsets[full ^ P]:
                if any((a[x] & P).bit_count() > 1 for x in members[T]):
                    continue
                rows = tuple(a[i] & T for i in roots)
                backed = {(x, y) for x, y in induced[T] if a[x] & a[y] & (T | P)}
                sigma = 0
                for i, row in zip(roots, rows):
                    for x in members[row]:
                        if a[x] & row:
                            sigma += 1
                            backed.add((min(i, x), max(i, x)))
                assert backed <= marked
                loss = len(marked - backed)
                out = outputs(induced[T], rows)
                # X can include arbitrary extra deletions. Markings for P
                # use witnesses in R, including all of X and no exterior.
                for X in subsets[full ^ (P | T)]:
                    R = P | T | X
                    if any(not w & R for w in witnesses):
                        continue
                    m0 = exterior[R]
                    assert loss >= m0
                    assert out[0] + loss == len(marked) + sigma
                    for mu in out[1:]:
                        assert mu + loss == len(marked) + 2*sigma
                    counts['rows'] += 1
                    counts['outputs'] += len(out)
                    counts['adjacent roots'] += bool(induced[P])
                    counts['positive exterior and sigma'] += bool(m0 and sigma)
                    counts['extra descent h=1'] += (m0 <= sigma < loss)
                    counts['extra descent h=2'] += (m0 <= 2*sigma < loss)
    assert counts['hosts'] == 958 and all(counts.values())
    print('Five labels', dict(counts))


if __name__ == '__main__':
    if not __debug__:
        sys.exit('Assertions must be enabled')
    profiles(Path(sys.argv[1]))
    hosts()
