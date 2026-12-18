"""Close the set of blocked link colourings under recolouring two light stars."""
import csv
import sys
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import permutations

from triangleNine import L, allowed, bits, catalog, minimal, projections, upper


@lru_cache(None)
def projected(a, b):
    """Families of outside spokes at a light vertex, retaining each possible witness."""
    choices = set()
    for g in L[:7]:
        for v, N in enumerate(g):
            for y in N:
                if (len(N) - 1, len(g[y]) - 1) != (a, b):
                    continue
                order = sorted(N - {y}) + sorted(g[y] - {v})
                order += sorted(set(range(8)) - set(order) - {v, y})
                assert len(order) == 6
                all_spokes = (1 << 64) - 1
                ones = [sum(1 << j for j in range(64) if j >> i & 1) for i in range(6)]
                possible = {all_spokes}
                for i in range(6):
                    for j in range(i):
                        if order[i] in g[order[j]]:
                            cond = ones[i] | ones[j], all_spokes ^ (ones[i] & ones[j])
                            possible = {m & p for m in possible for p in cond}
                for i in reversed(range(a + b, 6)):
                    possible = {(m | (m >> (1 << i))) & ((1 << (1 << i)) - 1) for m in possible}
                assert set(minimal(possible)) == set(projections(g, v, y))
                for p in permutations(range(a)):
                    for q in permutations(range(a, a + b)):
                        perm = [1 << sum(1 << t for j, t in enumerate(p + q) if w >> j & 1)
                                for w in range(1 << (a + b))]
                        choices.update(sum(perm[w] for w in bits(m)) for m in possible)
    # For each designated string retain minimal families containing it.
    return set().union(*(minimal(f for f in choices if f >> x & 1) for x in range(1 << (a + b))))


@lru_cache(None)
def options(a, c):
    """Each mask is a set of patterns on xy, xA, yC, in that bit order."""
    result = set()
    for b in (1, 2):
        for f in projected(a, b):
            for g in projected(c, b):
                z = 0
                for x in bits(f):
                    for y in bits(g):
                        p = (x % (1 << a)) | ((y % (1 << c)) << a)
                        z |= allowed(x >> a, y >> c, b) << (2 * p)
                if z:
                    result.add(z)
    return sorted(result)


@lru_cache(None)
def index(a, c):
    masks = options(a, c)
    rows = [0] * (2 << (a + c))
    for k, mask in enumerate(masks):
        for j in bits(mask):
            rows[j] |= 1 << k
    return (1 << len(masks)) - 1, rows


@lru_cache(None)
def supported(a, c, present):
    # Retain precisely the union of the option masks contained in present.
    keep, rows = index(a, c)
    for w in bits(((1 << len(rows)) - 1) ^ present):
        keep &= ~rows[w]
        if not keep:
            return 0
    return sum(1 << j for j in bits(present) if rows[j] & keep)


def blocked(g):
    """All colourings of the link g with no legal assignment to its spokes."""
    n = len(g)
    all_spokes = (1 << (1 << n)) - 1
    ones = [sum(1 << m for m in range(1 << n) if m >> i & 1) for i in range(n)]
    edges = [(i, j) for i, N in enumerate(g) for j in sorted(N) if i < j]
    cond = [(ones[i] | ones[j], all_spokes ^ (ones[i] & ones[j])) for i, j in edges]

    def visit(k, possible, word):
        if k == len(cond):
            if not possible:
                yield word
        else:
            for colour, mask in enumerate(cond[k]):
                yield from visit(k + 1, possible & mask, word | (colour << k))

    return edges, list(visit(0, all_spokes, 0))


def pair_blocks(g, edges, base, x, y):
    """Group colourings equal on all link edges outside the two stars."""
    A, C = sorted(g[x] - {y}), sorted(g[y] - {x})
    positions = [edges.index((x, y))]
    positions += [edges.index(tuple(sorted((x, z)))) for z in A]
    positions += [edges.index(tuple(sorted((y, z)))) for z in C]
    mask = sum(1 << j for j in positions)
    groups = defaultdict(list)
    for m in base:
        shift = sum(1 << k for k, j in enumerate(positions) if m >> j & 1)
        groups[m & ~mask].append((m, 1 << shift))
    return len(A), len(C), tuple(groups.values())


def sieve(remaining, a, c, blocks):
    for block in blocks:
        present = sum(z for w, z in block if w in remaining)
        if not present:
            continue
        keep = supported(a, c, present)
        if keep != present:
            for w, z in block:
                if not z & keep:
                    remaining.discard(w)


@lru_cache(None)
def tables(i):
    g = L[i]
    edges, base = blocked(g)
    return base, [((1 << x) | (1 << y), *pair_blocks(g, edges, base, x, y)) for x, y in edges]


def passes(i, m):
    base, pairs = tables(i)
    remaining = set(base)
    while remaining:
        size = len(remaining)
        for mask, a, c, blocks in pairs:
            if not mask & m:
                sieve(remaining, a, c, blocks)
                if not remaining:
                    return False
        if size == len(remaining):
            return True
    return False


def main():
    profiles = defaultdict(set)
    steps = defaultdict(set)
    for i, n, t, h, m in catalog():
        if n == 9 and h == 1 and t != 10:
            continue
        if not passes(i, m):
            continue
        profiles[n, t, h].add((i, m))
        for x, N in enumerate(L[i]):
            if m >> x & 1:
                j = sum(m >> y & 1 for y in N)
                steps[n, len(N), j].add((h, t))
    minima = [min(h for n, t, h in profiles if n == 9 and t == u) for u in range(10, 17)]
    print('Minimum number of neighbouring nines for t = 10 through 16', *minima, file=sys.stderr)
    assert minima == [1, 2, 2, 3, 3, 4, 5]
    with open('domainOneNine.csv') as f:
        header, *rows = csv.reader(f)
    out = csv.writer(sys.stdout, lineterminator='\n')
    out.writerow(header)
    counts, rank, local = Counter(), [], 0
    for row in rows:
        if row[0] == 'max9':
            b, s, t = int(row[3]), int(row[8]), int(row[9])
            if (9, t, s) not in profiles:
                local += 1
                continue
            bound = upper(b, s, t, profiles, steps)
            if bound < 3 * (92 + b // 2):
                rank.append((b, s, t, bound))
                continue
            counts[int(row[-1])] += 1
        out.writerow(row)
    print('Excluded locally', local, 'and by rank', rank, file=sys.stderr)
    print('Survivors by e', sorted(counts.items()), file=sys.stderr)
    assert local == 12 and rank == [(10, 2, 12, 288)]
    assert counts == {35: 22, 36: 34, 37: 25, 38: 17, 39: 9, 40: 3}


if __name__ == '__main__':
    main()
