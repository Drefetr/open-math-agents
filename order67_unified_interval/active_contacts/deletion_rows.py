"""Exact averaged deletion rows, using only standard Python 3.10+.
These are necessary conditions. F12 is imported from the Fourteen comparison.
"""
from functools import lru_cache
from math import comb

F12 = (91, 97, 104, 112, 120, 128, 136, 146, 157, 167, 178, 190, 201, 213,
       225, 237, 250, 261, 275, 289, 303, 319, 334, 350, 365, 381)


# Entry s is the excess drop on omitting s actives, proved by check_drop.
DROP = (0, 8, 14, 18, 24, 26, 28, 28, 28, 28, 26)


def light_cap(r):
    return 3 if r == 3 else r*r//4


def common_cap(mask):
    return (0, 4, 2, 2)[mask.bit_count()]


def check_drop(s, t):
    """Check the drop for t vertices of positive excess among s omissions."""
    r = s-t
    # A possible counterexample must have at least need internal edges.
    need = (8*s + 2*t - DROP[s])//2 + 1
    if need > min(s*s//3, light_cap(r) + r*t + t*t//3):
        return 0
    assert t <= 5
    checked = 0
    pairs = [(1 << i) | (1 << k) for i in range(t) for k in range(i)]
    for graph in range(1 << len(pairs)):
        edges = [p for i,p in enumerate(pairs) if graph >> i & 1]
        if len(edges) > t*t//3:
            continue
        small = [m for m in range(1 << t) if 1 <= m.bit_count() <= 3]
        triangles = [m for m in small if m.bit_count() == 3
                     and sum(p & m == p for p in edges) == 3]
        masks = [m for m in range(1 << t) if not any(p & m == p for p in triangles)]
        masks.sort(key=int.bit_count, reverse=True)

        def fill(prefix, cross, first):
            if len(prefix) == r:
                yield prefix, cross
                return
            for i in range(first, len(masks)):
                z = masks[i].bit_count()
                if len(edges) + light_cap(r) + cross + (r-len(prefix))*z < need:
                    break
                yield from fill(prefix + (masks[i],), cross+z, i)

        for x,cross in fill((), 0, 0):
            checked += 1
            degrees = []
            for i,m in enumerate(x):
                allowed = [n for j,n in enumerate(x)
                           if j != i and not any(p & m & n == p for p in edges)]
                cap = len(allowed)
                for p in small:
                    if p & m == p:
                        cap = min(cap, common_cap(p)+sum(p & n != p for n in allowed))
                degrees.append(cap)
            light = min(light_cap(r), sum(degrees)//2)
            for p in small:
                missing = [i for i,m in enumerate(x) if p & m != p]
                # Count internal edges of the common light neighbourhood,
                # then charge all others to at least one end outside it.
                light = min(light, (r-len(missing))*common_cap(p)//2
                            + sum(degrees[i] for i in missing))
                if (r >= 7 and p.bit_count() == 2
                        and r-len(missing) > max(4, (r+1)//2)):
                    # A balanced complete bipartite graph would violate the cap.
                    light = min(light, light_cap(r)-1)
            if t == 1 and r >= 8 and cross == r and light == light_cap(r):
                # Either the Mantel bound is strict or the heavy has degree
                # at least r+3. Either case gains at least two on the drop.
                assert r+3 >= 10
                assert cross + light - 1 < need
            else:
                assert len(edges) + cross + light < need
    return checked


def omitted_floor(a, s, order24=20):
    """Threshold for a witness omitting s active vertices."""
    assert 24 <= a <= 34 and 0 <= s <= a - 24
    e0 = order24 if a - s == 24 else 2*((a-s)//4+1)
    return e0 + DROP[s]


def delete_count(a, E, order24=20):
    """Every set of this many actives suffices for colourability."""
    return 1 + max([0] + [s for s in range(1, a-23)
                          if omitted_floor(a, s, order24) <= E])


@lru_cache(None)
def phi(j):
    assert 1 <= j <= 11
    n = 67-j
    f = [2*(i*i + F12[n-1-i-41]) - n*i for i in range(14)]
    g = [min(f[i]+f[w-i] for i in range(14) if 0 <= w-i <= 13)
         for w in range(27)]
    assert all(g[w] == f[w//2]+f[(w+1)//2] for w in range(27))
    assert all(g[w-1] >= g[w] for w in range(1, 27))
    assert all(g[w-1]+g[w+1] >= 2*g[w] for w in range(1, 26))
    return g


@lru_cache(None)
def exact(a, j, active, w, p, q):
    """Sum over all vertices of this coefficient must be nonnegative.
    p, q are bare and marked degrees into A, with R included.
    """
    g = phi(j)
    assert 0 <= p and 0 <= q and 2*p+q <= w <= 26
    assert p+q <= 13
    return -sum(comb(p, b)*comb(q, h)*comb(a-active-p-q, j-b-h)*g[w-2*b-h]
                for b in range(min(p, j)+1)
                for h in range(min(q, j-b)+1))


def linear(a, j, active, w):
    """Output coefficients for the vertex count, bare and marked incidences.
    Summing count*c0 + p*c1 + q*c2 over all profiles must be nonnegative.
    """
    g = phi(j)
    mult = j*(a-j if active else a-1)
    return (-(a-1)*(a-j*active)*g[w],
            -mult*(g[w-2]-g[w]), -mult*(g[w-1]-g[w]))


def replay():
    checks = sum(check_drop(s,t) for s in range(1,11) for t in range(s+1))
    print('Checked potentially dense omitted sets', checks)
    count = strict = 0
    for a in range(24, 35):
        for j in range(1, a-22):
            for active in (0, 1):
                for w in range(8 if active else 6, 19 if active else 27):
                    c, b, h = linear(a, j, active, w)
                    for p in range(0, min(w//2, 5 if active else 13)+1):
                        for q in range(8*active, min(13-p, w-2*p)+1):
                            left = a*(a-1)*exact(a, j, active, w, p, q)
                            right = comb(a, j)*(c+b*p+h*q)
                            assert left <= right
                            if j == 1:
                                assert left == right
                            strict += left < right
                            count += 1
    print('Compared exact and linear coefficients', count, 'strict', strict)
    print('a, minimum E for an omitted subset of size at least j, j=1..a-24')
    for a in range(24, 35):
        print(a, [min(omitted_floor(a, s) for s in range(j, a-23))
                  for j in range(1, a-23)])
        for E in range(8, 5*a+1, 2):
            j = delete_count(a, E)
            assert 1 <= j <= a-23
            assert all(omitted_floor(a, s) > E for s in range(j, a-23))
    assert all(delete_count(a, 20) == 1 for a in range(24, 35))
    assert delete_count(25, 26) == 1
    for j, e in enumerate((20, 26, 30, 36, 38, 40), 1):
        assert all(delete_count(a, e) <= j for a in range(24, 35))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for the replay')
    replay()
