"""Exhaustive local exchanges and a connected strict example for Exchange.md."""
from pathlib import Path
from itertools import product, combinations
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'Private'))
from pivot import graph, simple_tf, profile, vertices, independent
from seven import direct, labels, mask


def neighbours(j, x):
    n = 0
    for i in vertices(x):
        n |= j[i]
    return n


def enumerate_exchanges(n):
    # Fix X and U, vary I freely. These checks use no anchor hypotheses.
    edges = list(combinations(range(n), 2))
    full = (1 << n) - 1
    cases = sets_checked = strict = 0
    for flags in range(1 << len(edges)):
        j = graph(n, [edges[i] for i in vertices(flags)])
        if not simple_tf(j):
            continue
        rank, sets = profile(j)
        for x in sets[1:]:
            adj = neighbours(j, x)
            for u in sets:
                if u & ~adj or rank[adj & ~u] >= x.bit_count():
                    continue
                cases += 1
                strict += (adj & ~u).bit_count() >= x.bit_count()
                for i in sets:
                    if i & (x | u):
                        continue
                    updated = (i & ~adj) | x
                    assert independent(j, updated)
                    assert updated.bit_count() > i.bit_count()
                    assert updated & ~x == i & ~adj
                    sets_checked += 1
    print('Order, local exchanges, strict rank gains, traces', n, cases, strict, sets_checked)


def two_lists():
    # Counts of points available only to U, only to V, or to both.
    tests = 0
    for i, j, z, k in product(range(13), repeat=4):
        hall = min(i+z, j+z) >= k and i+j+z >= 2*k
        split = any(i+r >= k and j+z-r >= k for r in range(z+1))
        assert split == hall
        tests += 1
    print('Two-list tests', tests)


def example():
    edges = [(0,1),(0,3),(0,5),(1,2),(1,8),(2,4),(2,6),
             (2,9),(3,8),(4,7),(5,9),(6,7),(7,8)]
    j = graph(10, edges)
    assert simple_tf(j)
    full = 1023
    rank, sets = profile(j)
    b = rank[full]
    assert b == 5
    a, z, y, v, u = map(mask, ['34', '16', '089', '25', '37'])
    t, x = z, y
    adj = neighbours(j, x)
    w = x | (a & ~adj)
    forbidden = v | t
    assert adj & ~u == mask('125') == adj & forbidden
    assert rank[adj & ~u] == 2 < x.bit_count()
    # Even an injective assignment into the forbidden neighbours exists.
    assert all(j[i] >> k & 1 for i,k in [(0,5),(8,1),(9,2)])
    top = [i for i in sets if i.bit_count() == b]
    assert list(map(labels, top)) == ['13456', '13469', '04689']
    assert all(i & (a & ~adj) for i in top if not i & y)
    # Abstract second shore D=A,D'=A', with a valid E.
    assert not a & z and independent(j, mask('02'))
    assert all(rank[full & ~(i | mask('02'))] <= b-2 for i in [a,z])
    assert not any(not i & (a|z) and rank[full ^ i] < b for i in sets)
    lower = [i for i in sets if i.bit_count() == b-2 and not i & (a|z)]
    assert len(lower) == 6 and all(i & (u|w) for i in lower)
    out = a, y, z, u, v, w, t
    direct(j, out, b)
    print('Connected example rows, lower traces, output order and cap',
          list(map(labels,out)), len(lower), len(j)+7, b+1)


def direct_checks(n):
    # Use B=A, T=A' and Y=X. Keep all examples with no outside independent
    # transversal. U is the entire available part of N(X) when independent.
    full = (1 << n) - 1
    edges = list(combinations(range(n), 2))
    cases = 0
    for flags in range(1 << len(edges)):
        j = graph(n, [edges[i] for i in vertices(flags)])
        if not simple_tf(j):
            continue
        rank, sets = profile(j)
        b = rank[full]
        if b < 3:
            continue
        rows = [i for i in sets if rank[full ^ i] < b]
        for a,z in product(rows, repeat=2):
            if a & z or rank[full & ~(a|z)] > b-2:
                continue
            if any(not i & (a|z) for i in rows):
                continue
            outside = [i for i in sets if not i & (a|z)]
            for y,v in product(outside, repeat=2):
                if y & v or rank[full & ~(y|v)] >= b:
                    continue
                adj = neighbours(j,y)
                u = adj & ~(v|z)
                w = y | (a & ~adj)
                if rank[adj & ~u] >= y.bit_count() or not independent(j,u):
                    continue
                if rank[full & ~w] >= b:
                    continue
                direct(j, (a,y,z,u,v,w,z), b)
                cases += 1
    print('Order, direct outputs without an outside independent transversal', n, cases)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    for n in (4,5,6):
        enumerate_exchanges(n)
        direct_checks(n)
    two_lists()
    example()
