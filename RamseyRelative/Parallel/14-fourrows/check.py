"""Direct masks, two elimination orders, and pivot checks. Python 3.10+."""
from itertools import combinations, product
from collections import Counter

assert __debug__
SITES = "xyzuvwt"
EDGES = "xy yz xv zv yt uv vw wt tu".split()


def bits(mask):
    while mask:
        v = mask & -mask
        yield v.bit_length() - 1
        mask ^= v


def pack(indices):
    return sum(1 << i for i in indices)


def graph(n, edges):
    g = [0]*n
    for i, j in edges:
        g[i] |= 1 << j
        g[j] |= 1 << i
    return g


def stable(g, row):
    return all(g[v] & row == 0 for v in bits(row))


SITE_GRAPH = graph(7, [(SITES.index(a), SITES.index(b)) for a, b in EDGES])
MASKS = [i for i in range(128) if stable(SITE_GRAPH, i)]
INTERNAL = pack(map(SITES.index, 'xzuw'))


def direct(hits, deficit):
    # Exterior set has size b-deficit.
    return all(m & hits or m.bit_count() <= deficit+1 for m in MASKS)


def first(hits, deficit):
    return (hits & INTERNAL).bit_count() >= 3-deficit


def reverse(hits, deficit):
    x, y, z, u, v, w, t = (hits >> i & 1 for i in range(7))
    if not first(hits, deficit):
        return False
    if deficit == 0:
        return (y or (u and w)) and (t or (x and z)) and (v or (y and t))
    if deficit == 1:
        return (y or u or w) and (x or z or t)
    return True


def forward(hits, deficit):
    # 05 §2, with separate individual and union demands.
    x, y, z, u, v, w, t = (hits >> i & 1 for i in range(7))
    k = u or w
    missing = not (u and w and t)
    if deficit == 0:
        return (k and (y or u) and (y or w) and (y or v) and (v or t)
                and (x or z) and (not missing or (x and z)))
    if deficit == 1:
        return (y or k) and (k or (x and z)) and (not missing or x or z)
    return k or x or z


def masks():
    assert Counter(i.bit_count() for i in MASKS) == {0:1, 1:7, 2:12, 3:6, 4:1}
    for m in range(128):
        x, y, z, u, v, w, t = (m >> i & 1 for i in range(7))
        assert stable(SITE_GRAPH, m) == (not (y and (x or z or t))
                                         and not (t and (u or w))
                                         and not (v and (x or z or u or w)))
        for d in range(3):
            assert first(m, d) == all(i & m or i.bit_count() <= d+1
                                      for i in MASKS if not i & ~INTERNAL)
            assert bool(reverse(m, d)) == direct(m, d) == bool(forward(m, d))
    print("independent masks:", " ".join(''.join(SITES[i] for i in bits(m)) or '-'
                                         for m in sorted(MASKS, key=int.bit_count)))
    print("triangle patterns 128, trace tests 384, both elimination orders agree")


def rows_ok(g, rows):
    return all(stable(g, r) for r in rows) and all(not rows[i] & rows[j]
            for i in range(7) for j in bits(SITE_GRAPH[i]))


def verify(g, traces, b, rows):
    assert rows_ok(g, rows)
    for i in traces:
        hits = pack(k for k, r in enumerate(rows) if r & i)
        assert direct(hits, b - i.bit_count())


def controls():
    totals = Counter()
    for n in range(3, 6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            g = graph(n, [pairs[i] for i in bits(mask)])
            if not all(stable(g, r) for r in g):
                continue
            rows = [i for i in range(1 << n) if stable(g, i)]
            b = max(map(int.bit_count, rows))
            if b < 3:
                continue
            tops = [i for i in rows if i.bit_count() == b]
            trans = [r for r in rows if all(i & r for i in tops)]
            totals['graphs'] += 1
            for B, D in product(trans, repeat=2):
                if B & D:
                    continue
                totals['pairs'] += 1
                for i in bits(((1 << n)-1) & ~(B | D)):
                    f = 1 << i
                    if g[i] & (B | D) or any(g[j] & B for j in bits(g[i])):
                        continue
                    for j in bits(B):
                        X = D | f
                        W = (g[j] & ~D) | f
                        totals['far'] += 1
                        verify(g, rows, b, (X, B, g[i], B | g[i], 0, W, D))
                for a, d, e in combinations(bits(((1 << n)-1) & ~(B | D)), 3):
                    for i, j, k in ((a,d,e), (d,a,e), (e,a,d)):
                        p = (i, j, k)
                        S = pack(p)
                        if not stable(g, S) or g[i] & B or (g[j] | g[k]) & D:
                            continue
                        R = [g[l] | pack(h for h in p if h != l and not g[h] & g[l])
                             for l in p]
                        totals['triples'] += 1
                        verify(g, rows, b, (S, B, R[0], R[1], 0, R[2], D))
    print('orders 3-5:', dict(totals))
    g = graph(9, product(range(5), range(5, 9)))
    top, near = 31, 480
    rows = [s for s in range(512) if stable(g, s)]
    assert all(r & top == 0 or r & near == 0 for r in rows)
    assert all(not stable(g, (1 << i) | g[j]) for i, j in combinations(range(2,5), 2))
    print('K5,4:', len(rows), 'rows, none meeting both given traces, four rows impossible')


if __name__ == '__main__':
    masks()
    controls()
