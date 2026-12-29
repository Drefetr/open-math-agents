"""Independent controls for Wheel.md. Python 3, no external dependencies."""
from itertools import combinations, permutations, product
from functools import lru_cache


def fano():
    points = set(range(1, 8))
    lines = {frozenset([a, b, a ^ b]) for a, b in combinations(points, 2)}
    flags = [(a, line) for line in lines for a in line]
    hexagons = []
    for tri in combinations(points, 3):
        if frozenset(tri) in lines:
            continue
        used = [next(line for line in lines if set(edge) <= line)
                for edge in combinations(tri, 2)]
        free_lines = lines.difference(used)
        assert any(all(p in line for p, line in zip(match, free_lines))
                   for match in permutations(points.difference(tri)))
        hexagons.append(set(tri) | set(used))
    assert len(hexagons) == 28
    for marker in points | lines:
        off = [cyc for cyc in hexagons if marker not in cyc]
        assert len(off) == 16
        special = [cyc for cyc in off if all(
            end not in cyc for flag in flags if marker in flag
            for end in flag if end != marker)]
        assert len(special) == 4
        for flag in flags:
            assert sum(set(flag) <= cyc for cyc in off) <= 7
            assert sum(set(flag) <= cyc for cyc in special) <= 2
            assert any(not cyc.intersection(flag) for cyc in special)
    print('Heawood: 28 central hexagons, all 14 markers and 21 flags checked')


def shapes(w):
    # Each tuple lists edges on at most four nodes.
    yield [(i, i + 1) for i in range(w)]
    if w == 3:
        yield [(0, i) for i in range(1, 4)]


def distances(edges):
    nodes = range(len(edges) + 1)
    d = [[0 if a == b else 20 for b in nodes] for a in nodes]
    for a, b in edges:
        d[a][b] = d[b][a] = 1
    for c, a, b in product(nodes, repeat=3):
        d[a][b] = min(d[a][b], d[a][c] + d[c][b])
    return d


@lru_cache(None)
def options(w, excess, shared, outside):
    # A cyclic order has one distinguished contact group between the two
    # degree-four vertices. If there is no shared repetition, pair any
    # singleton from each side for this purpose (four groups, <=7 ports).
    # For each of its possible representatives store
    # the minimum cyclic total over choices in the three other groups.
    # Only the cases w>=2 are needed. An outside repetition then cannot be
    # a triple, as at most two weight units remain on the opposite side.
    out = set()
    for tree in shapes(w):
        d = distances(tree)
        mandatory = [i for i in range(w + 1)
                     for _ in range(3 - sum(i in edge for edge in tree))]
        for extra in product(range(w + 1), repeat=excess):
            for seq in set(permutations(mandatory + list(extra))):
                for lens in product((1, 2), repeat=3):
                    if sum(lens) + shared != len(seq):
                        continue
                    start = shared
                    others = []
                    for size in lens:
                        others.append(seq[start:start + size])
                        start += size
                    if sum(4 - d[g[0]][g[1]] for g in others
                           if len(g) == 2) > outside:
                        continue
                    common = seq[:shared]
                    pair = tuple(d[i][j] for i, j in combinations(common, 2))
                    best = tuple(min(d[i][a] + d[a][b] + d[b][c] + d[c][i]
                                     for a, b, c in product(*others))
                                 for i in common)
                    out.add((pair, best))
    return out


def corner_check():
    for a, b in product((2, 3), repeat=2):
        totals = set()
        for excess in range(5 - b):
            for m in range(1, 4):
                # Losses at both vertices, counted once on shared ports.
                if a - 1 + b + excess - 1 - (m - 1) > 3:
                    continue
                left = options(a, 0, m, 4 - b - excess)
                right = options(b, excess, m, 4 - a)
                for (u, L), (v, R) in product(left, right):
                    if all(x + y >= 4 for x, y in zip(u, v)):
                        degree_four = min(x + y for x, y in zip(L, R))
                        totals.add(degree_four + 2 * (8 - a - b - excess))
        assert all(x < 24 for x in totals)
        print('s=3, weights', (a, b), 'cyclic bound', max(totals, default=None))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    fano()
    corner_check()
