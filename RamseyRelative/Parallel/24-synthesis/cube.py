"""Reduced controls for Matching and Debt. No graph-existence assumptions are checked here."""
from itertools import combinations, product


def check(value):
    if not value:
        raise ValueError('failed control')


for k in range(1, 9):
    def points(word):
        return sum(x << (2*i) for i, x in enumerate(word))

    traces = {points(w) for w in product((1, 2), repeat=k)}
    isolated = set()
    for w in product((0, 1, 2), repeat=k):
        row = points(w)
        missed = [t for t in traces if not row & t]
        check(len(missed) == 2**w.count(0))
        if len(missed) == 1:
            isolated.add(missed[0])
    check(isolated == traces)
    print('matching', k, 'rows', 3**k, 'isolated demands', len(isolated))

sites = 'xyzuvwt'
cut = 'xy yz zv yt uv vw wt tu'.split()
masks = [frozenset(m) for k in range(8) for m in combinations(sites, k)
         if not any(set(e) <= set(m) for e in cut)]
check(all(m & set('xzvuw') for m in masks if len(m) == 2))
check({m for m in masks if len(m) == 3 and not m & set('uw')}
      == {frozenset('xzt'), frozenset('xvt')})
check(all(m & set('uw') for m in masks if len(m) >= 4))
check(max(map(len, masks)) == 4)
print('independent masks by size', *[sum(len(m) == k for m in masks) for k in range(5)])
for l in range(1, 501):
    for j in range(501):
        check(j - max(10*j, 4*l) <= -3*l)
        check(3+l-3*l <= 1)
print('positive new counts 1..500 and outside counts 0..500 passed')


def charge(m):
    if any(set(pair) <= m for pair in ('xz','uw','xw','xt')):
        return 2
    return int(bool(m & set('xzuwt')))


# Maximize the projected excess in the relaxed 20 §3 count. Keep the actual
# site masks, derangement edges and resource-bearing u,w. Extra vertices may
# be selected for every reserved label. Only newly missing labels cost a unit.
for n in (2, 3):
    indices = range(n)
    universe = (1 << n)-1
    products = []
    for sel in product(masks, repeat=n):
        if any(a in sel[i] and b in sel[(i+1)%n] for a,b in ('yv','yt','vy','vu') for i in indices):
            continue
        use = sum(1 << i for i,m in enumerate(sel) if m & set('uw'))
        score = sum(len(m)-1-charge(m) for m in sel)
        products.append((sel,use,score))
    count = 0
    edges = list(combinations(indices, 2))
    for flags in product((0,1), repeat=len(edges)):
        arcs = [e for e,f in zip(edges, flags) if f]
        sets = [a for a in range(1 << n) if not any(a>>i & a>>j & 1 for i,j in arcs)]
        best = {}
        for sel,use,score in products:
            if not any('w' in sel[i] and 'z' in sel[j] for i,j in arcs):
                best[use] = max(best.get(use,-100), score)
        for rows in product(range(1, 1 << n), repeat=n):
            union = [0]
            for row in rows:
                union += [x | row for x in union]
            for reserved in range(1 << n):
                cost = [(x & ~reserved).bit_count() for x in union]
                exact = max(a.bit_count()-cost[a] for a in sets)
                check(max(v-cost[a] for a,v in best.items()) == exact)
                count += 1
    print('relaxed debt count, blocks', n, 'graphs/list/reservation cases', count)
