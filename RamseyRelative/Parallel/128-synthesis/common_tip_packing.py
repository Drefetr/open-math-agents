"""Small deterministic regressions for CommonTipPacking."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations


def subsets(xs):
    for k in range(len(xs) + 1):
        for s in combinations(sorted(xs), k):
            yield set(s)


def graph(lists):
    adj = defaultdict(set)

    def join(u, v):
        adj[u].add(v)
        adj[v].add(u)

    for i, support in enumerate(lists):
        a, b = f'a{i}', f'b{i}'
        join(a, b)
        for z in support:
            join(a, z)
            join(b, z)
    for v, near in adj.items():
        for x, y in combinations(near, 2):
            assert y not in adj[x] or not (near & adj[x] & adj[y])
    return adj


def tips(adj, live):
    return {(a, b): adj[a] & adj[b] & live
            for a in live for b in adj[a] & live if a < b}


def charge():
    adj = graph([set('uvw')] * 6 + [set('vw')] * 2)
    live = set(adj)
    paid = defaultdict(list)
    for z in 'uv':
        for edge, row in tips(adj, live).items():
            if z in row and len(row) > 1:
                paid[edge].append(len(row)-1)
        live.remove(z)
    assert paid['a0', 'b0'] == [2, 1]
    for rs in paid.values():
        assert rs == sorted(set(rs), reverse=True)
        assert sum(Fraction(1, r*r) for r in rs) < 2


def close(rows, seed, sample):
    u = seed.copy()
    while True:
        for row in rows:
            if u & row and len(row-u) >= 2 and row-u <= sample:
                u.update(row)
                break
        else:
            return u


def absorption():
    adj = graph([set(s) for s in ('xuv', 'vwt', 'ts', 'xu', 'wsy')])
    rows = list(tips(adj, set(adj)).values())
    assert close(rows, {'x'}, set('uvwt')) == set('xuvwt')
    for sample in subsets(set('uvwts')):
        for seed in subsets(set('xy')):
            u = close(rows, seed, sample)
            sole = set().union(*(r-u for r in rows if r & u and len(r-u) == 1))
            exposed = set().union(*(r-seed for r in rows
                                     if r & seed and r <= seed | sample))
            assert exposed <= u | (sample & sole)


def virtual():
    # In the virtual deletion the spine becomes bare. Keep using the old
    # selection and test the exchange back in the original graph.
    rows = [set(s) for s in ('pqz', 'qrw', 'rswz')]
    pivots = set('pqrs')
    adj = graph(rows)
    t = {f'{c}{i}' for i in range(len(rows)) for c in 'ab'}
    edges = [{f'a{i}', f'b{i}'} for i in range(len(rows))]
    assert all(adj[a] & adj[b] - pivots for a, b in edges)
    for u in subsets(set('zw')):
        ignored = [i for i, r in enumerate(rows) if r <= u | pivots]
        affected = set().union(*(rows[i] & pivots for i in ignored))
        for drop in subsets(t):
            active = [i for i, edge in enumerate(edges) if not edge & drop]
            available = pivots - set().union(*(rows[i] for i in active if i not in ignored))
            returned = available - affected
            assert all(not returned & rows[i] for i in active)
            assert len(available)-len(returned) <= len(affected)


def packing():
    # Distinct path edges live on disjoint pairs inside one safe selection.
    # Several can have the same tip or multiple pivot tips.
    rows = [set(s) for s in ('pqu', 'qu', 'ruv', 'sv', 'twy', 'xy')]
    pivots = set('pqrstx')
    adj = graph(rows)
    live = set(adj) - pivots
    for z in (set(), {'w'}, {'y'}):
        surviving = tips(adj, live-z)
        if any(not surviving[f'a{i}', f'b{i}'] for i in range(len(rows))):
            continue
        for order in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
            used, missed = set(), []
            for j in order:
                ids = [2*j, 2*j+1]
                possible = [surviving[f'a{i}', f'b{i}'] - used for i in ids]
                if all(possible):
                    used.update(min(s) for s in possible)
                else:
                    missed.append(ids[possible.index(set())])
            seed = z | used
            charged = set()
            for i in missed:
                assert rows[i] & seed and rows[i] <= seed | pivots
                x = 'pqrstx'[i]
                assert x in rows[i]
                charged.add(x)
            assert len(charged) == len(missed)


if __name__ == '__main__':
    charge()
    absorption()
    virtual()
    packing()
    print('CommonTipPacking checks passed')
