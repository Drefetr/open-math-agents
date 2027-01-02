"""Small exact checks for PhysicalHall.md. Run with assertions enabled."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from cut_rewiring import edge, powers, safe, rank
from private_cuts import graph


def actions(r, e, u, rows):
    n = graph(r, e)[0]
    opts = {(v, j) for v in u for j, b in enumerate(rows)
            if all(v != t and t not in n[v] and not n[v] & n[t] for t in b)}

    def clashes(v, j, w, k):
        return (v in rows[k] or w in rows[j]
                or (v in n[w] and rows[j] & rows[k])
                or (v == w and any(n[t] & rows[k] for t in rows[j])))
    return {i: {j for j in opts-{i} if clashes(*i, *j)} for i in opts}


def independent(adj):
    return [f for f in powers(adj) if all(not adj[i] & f for i in f)]


def joint(adj):
    # Test (4) and the generating function in (5) before Markov.
    lam = {i: Q(k+1, 4) for k, i in enumerate(sorted(adj))}
    weight = {f: prod(lam[i] for i in f) for f in independent(adj)}
    z = sum(weight.values())
    miss = {i: 1/(1+lam[i]/prod(1+lam[j] for j in adj[i])) for i in adj}
    for q in powers(adj):
        assert sum(t for f, t in weight.items() if not f & q) <= z*prod(miss[i] for i in q)
    for w in powers({v for v, j in adj}):
        for x in (Q(1, 3), Q(3, 4)):
            actual = sum(t*x**len({j for v, j in f if v in w}) for f, t in weight.items())
            bound = prod(x+(1-x)*prod(miss[v, j] for v, j in adj if j == k and v in w)
                         for k in {j for v, j in adj})
            assert actual <= z*bound


def check(r, e, links, rows, extra=()):
    u = set.union(*links)
    adj = actions(r, e, u, rows)
    m = len(links)
    sources = set(range(-m, 0))
    targets = [-m-1-j for j in range(len(rows))]
    pivots = sources | set(targets)
    old = e | {edge(p, v) for p, link in zip(sorted(sources)+targets, links+rows) for v in link}
    old.update(extra)
    graph(r | pivots, old)
    original = set(safe(r | pivots, old))
    assert frozenset(pivots) in original
    cap = max(map(len, original))
    count = wins = 0
    for f in independent(adj):
        def free(w):
            return {targets[j] for v, j in f if v in w}
        b = max(min(m, len(w))-len(free(w)) for w in powers(u))
        out = e | {edge(v, t) for v, j in f for t in rows[j]}
        graph(r, out)
        for t in safe(r, out):
            q = free(t & u)
            assert t | q in original
            assert (t-u) | sources | q in original
            assert len(t) <= cap-m+b
        count += 1
        wins += b == 0
    return count, wins


def pentagon():
    r = set(range(10))
    cycle = {edge(i, (i+1) % 5) for i in range(5)}
    core = cycle | {edge(5, i) for i in range(5)} | {edge(5, 6)}
    old = core | {edge(i, j) for i in range(5) for j in range(10, 13)}
    old |= {edge(i, i+6) for i in range(7, 10)}
    assert rank(set(range(16)), old) == rank(r, core) == 9
    matched = {1, 3, 4}
    out = core | {edge(i, j) for i, j in zip(sorted(matched), range(7, 10))}
    graph(r, out)
    assert rank(r, out) == 6
    assert all(len(t & matched) >= 1 for t in cycle)
    assert max(sum(bool(w & p) for p in cycle) for w in safe(set(range(5)), cycle)) == 4


if __name__ == '__main__':
    # Overlapping target links and a supported target pair.
    e = {edge(0, 1), edge(2, 3)}
    links = [{0, 1}, {0, 1}]
    rows = [{2, 3}, {3, 4}, {5}]
    joint(actions(set(range(6)), e, {0, 1}, rows))
    print('Shared targets, installations and full wins:', check(set(range(6)), e, links, rows))
    # Source and target roles overlap. Different vertices have different lists.
    e = {edge(0, 1), edge(3, 4)}
    links, rows = [{0, 1}, {1, 2}], [{2}, {3}, {4}]
    joint(actions(set(range(5)), e, {0, 1, 2}, rows))
    print('Mixed roles, installations and full wins:', check(set(range(5)), e, links, rows))
    # Safe opened union with a supported source pair and a source-target pair.
    print('Adjacent pivots:', check(set(range(5)), set(), [{0, 1}, {0, 2}],
                                    [{1}, {3}, {4}], [edge(-2, -1), edge(-2, -3)]))
    pentagon()
    print('Shared pentagon: exact rank drop 3.')
