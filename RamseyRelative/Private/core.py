"""Exterior re-anchoring controls. Python 3.10+, standard library."""
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from Alternating.split import attach
from Folding.critical import augment, independent, profile
from glue import alpha, graph, simple_tf, vertices, edge


def isolate_ball(j, q):
    return j[q] | (1 << q)


def second_ball(j, q):
    mask = isolate_ball(j, q)
    for t in vertices(j[q]):
        mask |= j[t]
    return mask


def core(j, b, X, Z, q, joined):
    n = len(j)
    t = attach(j, X | (1 << q), X | j[q], Z)
    if joined:
        edge(t, n, n+2)
        edge(t, n+1, n+2)
    assert len(t) == n+3 and simple_tf(t) and alpha(t) <= b
    return t


def finish(j, h, b):
    n = len(j)
    assert simple_tf(h) and len(h) == n+7
    assert all(h[i] & ((1 << n)-1) == j[i] for i in range(n))
    assert alpha(h) <= b+1


def far(j, b, X, Z, q, r):
    t = core(j, b, X, Z, q, True)
    assert not isolate_ball(t, q) & isolate_ball(t, r)
    n = len(t)
    h = attach(t, 1 << q, 1 << r, t[q], t[r])
    for k in range(4):
        edge(h, n+k, n+((k+1) % 4))
    finish(j, h, b)


def independent_sites(j, b, X, Z, q, r):
    t = core(j, b, X, Z, q, False)
    changed = Z | (1 << r)
    assert independent(j, changed) and changed != Z
    h = augment(t, len(j)+2, r, changed)
    finish(j, h, b)


def connected(j):
    reached = 1
    while True:
        old = reached
        for i in vertices(old):
            reached |= j[i]
        if reached == old:
            return reached == (1 << len(j))-1


def test(n):
    pairs = list(combinations(range(n), 2))
    full = (1 << n)-1
    graphs = dis = tested = by_far = by_sites = 0
    for flags in range(1 << len(pairs)):
        j = graph(n, [pairs[k] for k in vertices(flags)])
        if not simple_tf(j):
            continue
        rk, sets = profile(j)
        b = rk[-1]
        if b < 3:
            continue
        graphs += 1
        candidates = [s for s in sets if rk[full ^ s] < b]
        solutions = {}
        eligible = False
        for X in candidates:
            for Z in candidates:
                if X & Z:
                    continue
                eligible = True
                for q in range(n):
                    ball = second_ball(j, q)
                    if X & ball or Z >> q & 1:
                        continue
                    if not j[q] & Z and full & ~(X | ball):
                        r = next(vertices(full & ~(X | ball)))
                        solutions.setdefault('far', (j, b, X, Z, q, r))
                    if rk[full & ~(X | Z)] <= b-2:
                        r = next((i for i in vertices(full ^ Z) if not j[i] & Z), None)
                        if r is not None:
                            solutions.setdefault('independent', (j, b, X, Z, q, r))
                    if len(solutions) == 2:
                        break
                if len(solutions) == 2:
                    break
            if len(solutions) == 2:
                break
        if not eligible:
            continue
        tested += 1
        if not connected(j):
            dis += 1
            assert solutions
        if 'far' in solutions:
            far(*solutions['far'])
            by_far += 1
        if 'independent' in solutions:
            independent_sites(*solutions['independent'])
            by_sites += 1
    print('Order, graphs, with disjoint pair, disconnected among them, path outputs, independent outputs',
          n, graphs, tested, dis, by_far, by_sites)


def product_example():
    # Delete label 0 of the graph with steps 1 and 5 modulo 13.
    g = graph(13, [(i, (i+d) % 13) for i in range(13) for d in (1, 5)])
    assert simple_tf(g)
    s = [x >> 1 for x in g[1:]]
    a = g[0] >> 1
    rk, sets = profile(s)
    assert rk[-1] == 4 and a.bit_count() == 4
    full = (1 << 12)-1
    tops = [t for t in sets if t.bit_count() == 4]
    assert [t for t in sets if rk[full ^ t] < 4] == [a]
    assert rk[full ^ a] == 3
    disjoint = [u for u in sets if not u & a]
    assert all(rk[full & ~(u | v)] == 4 for u in disjoint for v in disjoint)
    private = [t & ~a for t in tops if (t & a).bit_count() == 1]
    tau = lambda rows: min(m.bit_count() for m in range(1 << 12) if all(m & r for r in rows))
    assert tau(tops) == 4 and tau(private) == 3
    j = s + [x << 12 for x in s]
    q = 12 + next(vertices(full ^ a))
    independent_sites(j, 8, a, a << 12, q, next(vertices(a)))
    print('Product factor order, independent sets, tops, private tops, outside pairs, hitting numbers',
          len(s), len(sets), len(tops), len(private), len(disjoint)**2, tau(tops), tau(private))
    print('Product example verified: 24 exterior vertices, 31 output vertices, cap 9')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    for n in range(3, 7):
        test(n)
    product_example()
