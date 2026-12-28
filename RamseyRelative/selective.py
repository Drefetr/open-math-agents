"""Check selective completion, local exchanges and their counting bound."""

from itertools import combinations, product
from math import comb

from glue import alpha, candidates, edge, graph, simple_tf, vertices


def subsets(s):
    u = s
    while True:
        yield u
        if not u:
            break
        u = (u - 1) & s


def independent(h, s):
    return all(not h[v] & s for v in vertices(s))


def selective(h, pairs):
    n = len(h)
    out = list(h) + [0]*len(pairs)
    for i, (x, y) in enumerate(pairs):
        assert x != y and not h[x] >> y & 1
        edge(out, n+i, x)
        edge(out, n+i, y)
        for a in vertices(h[x] & ~h[y]):
            for b in vertices(h[y] & ~h[x]):
                if not h[a] & h[b]:
                    edge(out, a, b)
    return tuple(out)


def check_pair(h, x, y, cap):
    n = len(h)
    out = selective(h, [(x, y)])
    assert simple_tf(out)
    d = h[x] | h[y]
    exterior = ((1 << n) - 1) & ~(d | (1 << x) | (1 << y))
    for a, b in combinations(vertices(d), 2):
        assert bool(out[a] >> b & 1) == (not h[a] & h[b])
    exact = local = True
    for u in subsets(d):
        if not independent(out, u):
            continue
        rem = exterior
        for a in vertices(u):
            rem &= ~h[a]
        # Isolates outside rem must be removed before taking alpha.
        restricted = tuple(row & rem if rem >> i & 1 else 0 for i, row in enumerate(h))
        residual = alpha(restricted) - (n - rem.bit_count())
        exact &= u.bit_count() + residual < cap
        if u & h[x] and u & h[y]:
            k = sum(not h[z] & ~d and bool(h[z] & u) for z in vertices(exterior))
            local &= u.bit_count() < 2 + k
    assert exact == (alpha(out) <= cap)
    assert not local or exact
    cheap = not h[x] & h[y] and all(
        any(h[z].bit_count() == 2 for z in vertices(h[a] & h[b]))
        for a, b in product(vertices(h[x]), vertices(h[y])) if h[a] & h[b])
    assert not cheap or local
    return cheap, local, exact


def count_bound(h):
    degrees = [row.bit_count() for row in h]
    return sum(degrees)//2 + sum(comb(d, 2) for d in degrees) + sum(
        (degrees[a]-1)*(degrees[b]-1) for row in h if row.bit_count() >= 3
        for a, b in combinations(vertices(row), 2))


def controls():
    h = graph(7, ((i, (i+1) % 7) for i in range(7)))
    assert alpha(h) == 3 and not candidates(h)
    fam = [s for s in subsets(127) if independent(h, s)]
    assert all(any(m.bit_count() == 3 and not m & a for m in fam) for a in fam)
    assert check_pair(h, 0, 3, 3) == (True, True, True)
    assert count_bound(h) == 14 < comb(7, 2)
    print('C7: no fixed extension, no full pair, selective (0,3) gives 8 at cap 3')
    h = graph(5, ((i, (i+1) % 5) for i in range(5)))
    assert check_pair(h, 0, 2, 2) == (False, False, False)


def exhaustive():
    totals = [0, 0, 0]
    multiple = overlap = graphs = 0
    for n in range(1, 7):
        es = list(combinations(range(n), 2))
        for mask in range(1 << len(es)):
            h = graph(n, (es[i] for i in vertices(mask)))
            if not simple_tf(h):
                continue
            graphs += 1
            c = alpha(h)
            local_pairs = []
            cheap_count = 0
            for x, y in es:
                if h[x] >> y & 1:
                    continue
                flags = check_pair(h, x, y, c)
                cheap_count += flags[0]
                for i, accepted in enumerate(flags):
                    totals[i] += accepted
                if flags[1]:
                    local_pairs.append((x, y))
                    overlap += bool(h[x] & h[y])
            assert comb(n, 2) - cheap_count <= count_bound(h)
            for size in range(2, n//2+1):
                for ps in combinations(local_pairs, size):
                    if any(x == y or h[x] & h[y] or h[x] >> y & 1
                           for p, q in combinations(ps, 2) for x, y in product(p, q)):
                        continue
                    out = selective(h, ps)
                    assert simple_tf(out) and alpha(out) <= c
                    multiple += 1
    print(f'{graphs} labelled triangle-free graphs, accepted pairs '
          f'(degree-two test, local, exact)={totals}, local with shared neighbour={overlap}, '
          f'joint local passes={multiple}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    controls()
    exhaustive()
