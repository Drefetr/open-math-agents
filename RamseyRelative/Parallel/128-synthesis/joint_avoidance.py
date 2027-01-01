"""Check JointAvoidance with the standard library, without Ramsey search."""
from collections import Counter
from itertools import combinations, product
from random import Random
from candidate_reset import safe
from contact_tables import edge, subs
from enforcement_price import append, ranks
from exterior_rows import conflicts
from heavy_wiring import graph
from return_joins import induced


def independent(g, S):
    return all(not g[x] & S for x in S)


def maximal(g):
    return [S for S in subs(g) if independent(g, S) and
            all(g[x] & S for x in set(g)-S)]


def sets(words):
    return {frozenset(map(int, w)) for w in words.split()}


def control(stats):
    g = graph(10, [(x, int(y)) for x, row in enumerate(
        ['369', '9237', '658', '84', '75', '9', '7', '8', '9']) for y in row])
    assert all(g[x] & g[y] for x, y in combinations(g, 2) if x not in g[y])
    assert all(len(t) == 2 for t in conflicts(g))
    tops = sets('0148 0158 2379 1468 1568')
    A = maximal(g)
    assert set(A) == tops | sets('024 027 057 249 369 469 356 357')
    for S in A:
        assert any(not S & T for T in tops)
    # All depth tests on the base, with the same disjoint partner
    # surviving restriction. Uniform blow-ups follow by projection.
    for I in subs(g):
        if independent(g, I):
            T = next(T for T in tops if not I & T)
            for D in subs(g):
                assert not (T-D) & (I-D) and len(T-D) >= 4-len(D)
                stats['deletion and row pairs'] += 1
    k = induced(g, set(g)-{0})
    B = maximal(k)
    assert set(B) == sets('2379 1468 1568 249 369 469 356 357')
    large = [S for S in B if len(S) == 4]
    hitting = {S for S in B if all(S & T for T in large)}
    assert hitting == sets('369 469 356')
    assert all(any(S & T == {6} for T in large) and not S & {1, 8} for S in hitting)
    I, J = sets('469 356')
    assert ranks(k, I) == ranks(k, J) == (4, 3)
    assert ranks(k, I | J) == (4, 2)
    append(k, I)
    append(k, J)
    assert len(k) == 11 and ranks(k)[0] == 4
    assert all(len(t) == 2 for t in conflicts(k))


def trial(rng, stats):
    g = graph(7, [])
    for x, y in combinations(g, 2):
        common = g[x] & g[y]
        if rng.random() < .45 and independent(g, common):
            edge(g, x, y)
    bans = conflicts(g)
    choices = subs(g)
    safe_sets = [S for S in choices if safe(S, bans)]
    c = max(map(len, safe_sets))

    def price(U):
        return c-max(len(S) for S in safe_sets if not S & U)

    pool = [S for S in choices if independent(g, S)]
    rows = [rng.choice(pool) for _ in range(3)]
    weights = [2, 1, 1]
    out = induced(g, set(g))
    for I, w in zip(rows, weights):
        for _ in range(w):
            append(out, I)
    predicted = c+max(sum(weights[i] for i in J) -
                      price(set().union(*(rows[i] for i in J))) for J in subs(range(3)))
    assert ranks(out)[0] == predicted
    stats['reconstructions'] += 1
    stats['with triangles'] += any(len(t) == 3 for t in bans)

    I = max(pool, key=price)
    h = price(I)
    if not h:
        return
    lists = [rng.choice(pool)-I for _ in range(h)]
    D = [set().union(*(g[x] for x in P)) & I for P in lists]
    if not all(len(J)+len(set.intersection(*(D[i] for i in J))) <= h
               for J in subs(range(h)) if J):
        return
    out = induced(g, set(g))
    append(out, I)
    for P, lost in zip(lists, D):
        append(out, P | (I-lost))
    # The only possible excess needs every new site.
    assert ranks(out)[0] == c+int(price(I.union(*lists)) == h)
    stats['intersection tests'] += 1


if __name__ == '__main__':
    counts = Counter()
    control(counts)
    rng = Random(151)
    for _ in range(80):
        trial(rng, counts)
    print(dict(counts))
