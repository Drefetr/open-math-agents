"""Checks for ReservedSites, using only the standard library."""
from collections import Counter
from itertools import combinations, product
from random import Random

from candidate_reset import safe
from contact_tables import edge, subs
from exterior_rows import conflicts
from heavy_wiring import graph
from joint_avoidance import independent, maximal, sets
from return_joins import induced


def table(g):
    bans = conflicts(g)
    selections = [s for s in subs(g) if safe(s, bans)]
    c = max(map(len, selections))
    return c, {U: c-max(len(s-U) for s in selections) for U in subs(g)}


def install(g, rows, template):
    out = induced(g, set(g))
    start = len(g)
    for i, row in enumerate(rows, start):
        out[i] = set()
        for x in row:
            edge(out, i, x)
    for i, j in template:
        edge(out, start+i, start+j)
    bans = conflicts(out)
    assert all(len(t) == 2 for t in bans if max(t) >= start)
    return max(len(s) for s in subs(out) if safe(s, bans))


def digits(word):
    return frozenset(map(int, word))


def control():
    g = graph(8, [tuple(map(int, w)) for w in '07 03 12 14 23 25 34 47 45 46'.split()])
    assert set(maximal(g)) == sets('024 0156 13567 026 267')
    c, f = table(g)
    rows = [s for s in f if independent(g, s)]
    assert c == 5 and max(f[s] for s in rows) == 3
    assert all(4 not in s for s in rows if f[s])
    assert max(f[i]+f[j] for i, j in product(rows, repeat=2) if not i & j) == 4
    I, J = digits('0156'), digits('267')
    assert (f[I], f[J], f[I | J]) == (3, 2, 4)
    U, V = digits('15'), digits('36')
    assert f[U] == f[V] == 2
    assert install(g, [I, I, J, J], []) == c
    assert install(g, [U, V, I, I, J], [(0, 1)]) == c
    cycle = list(map(digits, '13 56 17 35 67'.split()))
    assert all(f[row] == 2 for row in cycle)
    links = [(i, (i+1) % 5) for i in range(5)]
    assert install(g, cycle+[I], links) == c


def trial(rng, stats):
    g = graph(6, [])
    for x, y in combinations(g, 2):
        if rng.random() < .38 and independent(g, g[x] & g[y]):
            edge(g, x, y)
    c, f = table(g)
    rows = [S for S in f if independent(g, S)]
    pos = [S for S in rows if f[S]]
    if not pos:
        return
    # A valid h for independent completions and all reserved edge tests
    # at unit reserve. No claim of extremal order on these small inputs.
    h = max(min(f[i]+f[j], f[i | j]) for i, j in product(pos, repeat=2))
    pair = next(((u, v) for u, v in product(pos, repeat=2) if not u & v), None)
    if pair:
        for _ in range(3):
            i, j = rng.choices(pos, k=2)
            n = min(f[i | j]-1, f[i]+f[j]-2)
            x = min(n, f[i]-1)
            if n > 3:
                continue
            assert install(g, list(pair)+[i]*x+[j]*(n-x), [(0, 1)]) == c
            stats['mixed outputs'] += 1
            stats['marked hosts'] += any(len(t) == 3 for t in conflicts(g))
            stats['both rows used'] += 0 < x < n
    # Include all balanced complete bipartite templates in this bound.
    p = max(min(f[i], f[j]) for i, j in product(rows, repeat=2) if not i & j)
    h = max(h, 2*p)
    for i, j in product(pos, repeat=2):
        if min(f[i], f[j]) >= p:
            h = max(h, min(f[i | j]+p, f[i]+f[j]))
    for i, j in product(pos, repeat=2):
        a, b, g0 = f[i], f[j], f[i | j]
        if a+b <= h:
            continue
        r = h+1-g0
        u, v = a-r+1, b-r+1
        X = i & j
        assert g0+p <= h and len(X) >= u+v-1
        stats['intersection bounds'] += 1
        if len(X) == u+v-1:
            bans = conflicts(g)
            T = [s for s in f if len(s) == c-r+1 and safe(s, bans)]
            for row, size in ((i, u), (j, v)):
                traces = {s & X for s in T if not s & (row-X)}
                assert {w for w in subs(X) if len(w) == size} <= traces
            stats['threshold pairs'] += 1


if __name__ == '__main__':
    control()
    stats = Counter()
    rng = Random(3151)
    for _ in range(70):
        trial(rng, stats)
    print(dict(stats))
