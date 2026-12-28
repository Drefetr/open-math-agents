"""Finite checks for Pivot.md. Python 3.10+ standard library, run with -B."""
from itertools import combinations, product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from Alternating.split import attach
from Folding.critical import independent, profile
from glue import alpha, graph, edge, simple_tf, vertices

# Labels x,y,z,u,v,w,t in that order.
EDGES = ((0,1), (1,2), (0,4), (2,4), (1,6), (3,4), (4,5), (5,6), (6,3))


def shape():
    d = graph(7, EDGES)
    assert simple_tf(d)
    _, free = profile(d)
    maximal = {''.join('xyzuvwt'[i] for i in vertices(s))
               for s in free if not any(s != t and s & t == s for t in free)}
    assert maximal == {'xzuw','xzt','yuw','yv','vt'}
    print('Maximal independent site sets', sorted(maximal))


def output(j, rows, b):
    n = len(j)
    h = attach(j, *rows)
    for x, y in EDGES:
        edge(h, n+x, n+y)
    assert len(h) == n+7 and simple_tf(h)
    assert [s & ((1 << n)-1) for s in h[:n]] == list(j)
    assert alpha(h) <= b+1
    return h


def pivot(j, b, a, other, L, q, support):
    # support avoids a and q and hits every private top at q.
    Q = 1 << q
    assert Q & L and not L & (a | other) and not support & (a | Q)
    u = j[q]
    w = Q | (a & ~u)
    rows = (a, L, other, u, L ^ Q, w, support & ~(u | L))
    h = output(j, rows, b)
    n = len(j)
    core = [s & ((1 << (n+3))-1) for s in h[:n+3]]
    parts = [h[n+i] & ((1 << (n+3))-1) for i in range(3, 7)]
    first, second = parts[0] | parts[2], parts[1] | parts[3]
    assert not first & second and all(independent(core, r) for r in parts)
    ranks, sets = profile(core)
    assert ranks[-1] <= b
    assert all(i & first and i & second for i in sets if i.bit_count() == b)


def verify(n):
    edges = list(combinations(range(n), 2))
    full = (1 << n)-1
    graphs = cases = unique = private = 0
    for flags in range(1 << len(edges)):
        j = graph(n, [edges[k] for k in vertices(flags)])
        if not simple_tf(j):
            continue
        ranks, sets = profile(j)
        b = ranks[-1]
        if b < 3:
            continue
        graphs += 1
        top = [m for m in sets if m.bit_count() == b]
        rows = [m for m in sets if ranks[full ^ m] < b]
        for a, other in product(rows, repeat=2):
            if ranks[full & ~(a | other)] > b-2:
                continue
            outside = [m for m in rows if not m & (a | other)]
            for L in outside:
                for q in vertices(L):
                    # Test every inclusion-minimal support for the private family.
                    need = [i for i in top if i & L == (1 << q)]
                    options = [m for m in sets if not m & (a | (1 << q))
                               and all(m & i for i in need)]
                    for support in options:
                        if any(m != support and m & support == m for m in options):
                            continue
                        pivot(j, b, a, other, L, q, support)
                        cases += 1
                        unique += len(outside) == 1
                        private += support not in rows
    print('Order, graphs, pivots, unique-row pivots, supports missing a top',
          n, graphs, cases, unique, private)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    shape()
    for n in range(3, 6):
        verify(n)
