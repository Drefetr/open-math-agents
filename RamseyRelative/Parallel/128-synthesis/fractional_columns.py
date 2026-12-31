"""Finite controls for FractionalColumns. No search over host graphs."""
from itertools import combinations, product
from math import comb, e, exp


def subsets(s, k):
    return map(frozenset, combinations(s, k))


def safe_sets(vertices, edges):
    triangles = [frozenset(t) for t in combinations(vertices, 3)
                 if all(pair in edges for pair in subsets(t, 2))]
    conflicts = triangles + [p for p in edges if not any(p <= t for t in triangles)]
    return [s for k in range(len(vertices)+1) for s in subsets(vertices, k)
            if all(not f <= s for f in conflicts)]


def projection():
    # Removing the tip makes 01 bare. Doubling an endpoint preserves that.
    v = frozenset(range(6))
    edges = [frozenset(p) for p in [(0, 1), (0, 2), (1, 2), (1, 3), (3, 4), (4, 5)]]
    old = safe_sets(v, edges)
    h = v - {2}
    safe = safe_sets(h, [p for p in edges if p <= h])
    assert frozenset([0, 1]) in old and frozenset([0, 1]) not in safe
    maxima = [s for s in safe if not any(s < t for t in safe)]
    for y, b in product(subsets({3, 4}, 1), subsets({0, 1, 5}, 3)):
        labels = list(h-y) + list(b)
        host = range(len(labels))
        lifted = [p for p in subsets(host, 2)
                  if frozenset(labels[i] for i in p) in edges]
        out = safe_sets(host, lifted)
        assert all(frozenset(labels[i] for i in s) in safe for s in out)
        assert max(map(len, out)) <= max(len(s)+len(b&s)-len(y&s) for s in maxima)


def weights():
    for c in (32, 63, 128):
        for r in range(8, c+1, 8):
            for d in range(1, r//8+1):
                for loss in range(c+1):
                    hits = 0 if loss > d else r//8+1
                    if hits <= c-loss:
                        assert r*(c-loss)-8*d*hits <= r*(c-d)
                for pool in range(r//8+1):
                    z = r//8-pool
                    assert 2*(r-pool-d)-4*z >= r
                # Use the exact total weight before testing the coarse bound.
                n, removed, paying = 512*c*c, 2*c+2, 4*r*c
                gain_num = c*(r*(n-removed)-8*d*paying)-n*r*(c-d)
                assert gain_num == r*(d*n-c*removed)-8*d*c*paying
                assert 2*gain_num >= r*(d*n-2*c*removed)


def tails():
    for n, draw, size in product((41, 96, 223, 512), (1, 5, 13, 32), (1, 3, 11, 37)):
        mean = draw*size/n
        dist = [comb(size, i)*comb(n-size, draw-i) for i in range(draw+1)]
        assert sum(dist) == comb(n, draw)
        lower = sum(x for i, x in enumerate(dist) if 4*i <= 3*mean)
        assert lower/sum(dist) <= exp(-mean/32)
        for d in (1, 4, 9, 16, 31):
            if 16*mean <= d:
                assert sum(dist[d//4+1:])/sum(dist) <= (4*e*mean/d)**(d/4)
            for hit in range(draw+1):
                if 2*hit > d:
                    assert 4*(hit-d//4) > d
                if 2*hit < d:
                    assert 4*(hit+d//4) < 3*d


if __name__ == "__main__":
    projection()
    weights()
    tails()
    print("OK: support loss, integer projection, hitting costs, weights, tails and trace radii")
