"""Small, deterministic controls for the graph constructions in Batches.md."""

from functools import lru_cache
from itertools import combinations


def points(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def edge(g, i, j):
    assert i != j
    g[i] |= 1 << j
    g[j] |= 1 << i


def triangle_free(g):
    return all(not g[i] & g[j] for i, row in enumerate(g) for j in points(row))


def graphs(n, required=(), optional=None):
    if optional is None:
        optional = list(combinations(range(n), 2))
    for edges in range(1 << len(optional)):
        g = [0] * n
        for i, j in required:
            edge(g, i, j)
        for k in points(edges):
            edge(g, *optional[k])
        if triangle_free(g):
            yield g


def independent(g, mask):
    return all(not g[i] & mask for i in points(mask))


def rank(g):
    # Direct deletion recursion on the extended graph, without projecting.
    @lru_cache(None)
    def visit(mask):
        if not mask:
            return 0
        v = max(points(mask), key=lambda i: (g[i] & mask).bit_count())
        if not (g[v] & mask):
            return mask.bit_count()
        rest = mask ^ (1 << v)
        return max(visit(rest), 1 + visit(rest & ~g[v]))

    answer = visit((1 << len(g)) - 1)
    visit.cache_clear()
    return answer


def check_extension(g, h):
    assert triangle_free(h)
    old = (1 << len(g)) - 1
    assert [row & old for row in h[:len(g)]] == g


def test_paths(g, paths, select_all=True):
    n = len(g)
    h = g + [0] * len(paths)
    for i, (p, r, a) in enumerate(paths):
        assert g[p] == 1 << r and g[r] >> a & 1
        edge(h, n+i, p)
        for q in points(g[a] & ~(1 << r)):
            edge(h, n+i, q)
        for j in range(i):
            if g[a] >> paths[j][2] & 1:
                edge(h, n+i, n+j)
    check_extension(g, h)
    assert rank(h) == rank(g)
    if select_all:
        for choice in range(1 << len(h)):
            if not independent(h, choice):
                continue
            old = choice & ((1 << n) - 1)
            for i in points(choice >> n):
                p, r, a = paths[i]
                old |= 1 << p
                if choice >> r & 1:
                    old ^= (1 << r) | (1 << a)
            assert old.bit_count() == choice.bit_count() and independent(g, old)


def test_clones(g, support):
    n = len(g)
    projection = list(range(n)) + [v for v in points(support) for _ in range(6)]
    h = [0] * len(projection)
    for i, x in enumerate(projection):
        for j in range(i):
            if g[x] >> projection[j] & 1:
                edge(h, i, j)
    check_extension(g, h)
    pairs = [(m.bit_count(), (m & support).bit_count()) for m in range(1 << n)
             if independent(g, m)]
    base = max(i for i, _ in pairs)
    exact = rank(h)
    assert exact == max(i + 6*a for i, a in pairs)
    for cap in range(base, 7*base + 1):
        if all(7*i <= cap or not a or i <= cap + 2 - 8*a for i, a in pairs):
            assert exact <= cap
    return base, exact


def site_edits():
    sites = "xyzuvwt"
    old = "xy yz xv zv yt uv vw wt tu".split()
    # Bits for X, X', V, K.  The rows Y and T are empty, and U=W=K.
    rows = [1, 0, 2, 8, 4, 8, 0]

    def build(edges):
        g = [0]*7
        for a, b in edges:
            edge(g, sites.index(a), sites.index(b))
        return g

    original = build(old)
    assert triangle_free(original) and rank(original) == 4
    for i, j in combinations(range(7), 2):
        changed = original.copy()
        changed[i] ^= 1 << j
        changed[j] ^= 1 << i
        assert not triangle_free(changed) or rank(changed) >= 4

    for add in (False, True):
        edges = [pair for pair in old if pair != "xv"] + (["xu"] if add else [])
        g = build(edges)
        assert triangle_free(g) and rank(g) == 4-add
        off = [{2, 4}, {4, 8}] + ([{1, 8}] if add else [])
        assert all(not rows[i] or not rows[j] or {rows[i], rows[j]} in off
                   for i in range(7) for j in points(g[i]))
        masks = [s for s in range(128) if independent(g, s)]
        fours = ["".join(sites[i] for i in points(s)) for s in masks if s.bit_count() == 4]
        assert fours == ([] if add else ["xzuw"])
        tests = 0
        for loss in range(3):
            for mask in range(16):
                if loss == 0 and mask != 15:
                    continue
                if loss == 1 and (not mask & 3 or mask & 12 != 12):
                    continue
                if loss == 2 and not add and not mask & 8:
                    continue
                for choice in masks:
                    available = all(not rows[i] & mask for i in points(choice))
                    assert not available or choice.bit_count() <= 1 + loss
                    tests += 1
        # Section 5. Distinct bits X,X',U,V,W. For each rank, compare
        # the full site formula with the stated residual hit conditions.
        distinct = [1, 0, 2, 4, 8, 16, 0]
        count = 0
        for loss in range(3):
            for hit in range(32):
                if loss == 0 and hit & 3 != 3:
                    continue
                if loss == 1 and not hit & 3:
                    continue
                expected = (hit & 28 == 28, bool(hit & 9 and hit & 20),
                            add or bool(hit & 23))[loss]
                exact = all(choice.bit_count() <= 1 + loss or
                            any(distinct[i] & hit for i in points(choice))
                            for choice in masks)
                assert exact == expected
                count += 1
        print(f"distinct-row rank patterns={count}")
        print(f"site-edits={1+add} rank={rank(g)} masks={len(masks)} trace-tests={tests}")


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    site_edits()
    for n in range(3, 7):
        total = singles = doubles = clones = 0
        for g in graphs(n):
            total += 1
            paths = [(p, r, a) for p in range(n) if g[p].bit_count() == 1
                     for r in points(g[p]) for a in points(g[r] & ~(1 << p))]
            for path in paths:
                test_paths(g, [path])
                singles += 1
            for x, y in combinations(paths, 2):
                if set(x).isdisjoint(y):
                    test_paths(g, [x, y])
                    doubles += 1
            if n <= 5:
                for support in range(1 << n):
                    test_clones(g, support)
                    clones += 1
        print(f"n={n} triangle-free={total} single={singles} double={doubles} clone-tests={clones}")

    paths = [(i, i+3, i+6) for i in range(3)]
    required = [(p, r) for p, r, a in paths] + [(r, a) for p, r, a in paths]
    optional = [xy for xy in combinations(range(3, 9), 2) if xy not in required]
    total = 0
    for g in graphs(9, required, optional):
        test_paths(g, paths, select_all=False)
        total += 1
    print(f"n=9 fixed triples with all admissible cross edges={total}")

    for leaves in (6, 7):
        g = [0] * (2 + 2*leaves)
        edge(g, 0, 1)
        for i in range(2, len(g)):
            edge(g, i % 2, i)
        base, result = test_clones(g, 3)
        assert (base, result) == (2*leaves, max(2*leaves, leaves+7))
        print(f"adjacent centres leaves-each={leaves} before={base} after={result}")


if __name__ == "__main__":
    main()
