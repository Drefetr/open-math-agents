"""Joint mixed-graph and contact test for e=20 and B=3. See MixedGraph.md."""
import csv
import json
import sys
import subprocess
import tempfile
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path
from typing import NamedTuple

if not __debug__:
    raise RuntimeError('Assertions required')

BASE = Path(__file__).resolve().parents[2]


class Witness(NamedTuple):
    cost: int
    profile: tuple
    mixed: tuple
    edges: tuple
    pure: tuple
    # One entry per mixed vertex: shared A-witness counts in ascending
    # mixed-neighbour order, and the sorted active link degree list.
    links: tuple


def keys():
    with (BASE / 'Survivors.csv').open() as src:
        keys = Counter(tuple(int(r[k]) for k in 'D u m5 m6 m7'.split())
                       for r in csv.DictReader(src) if r['aa'] == '3')
    assert len(keys) == 124 and set(keys.values()) == {3}
    return sorted(keys)


def profiles():
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp) / 'weights'
        subprocess.run(['g++', '-O3', '-std=c++17', str(BASE / 'Weights110.cpp'),
                        '-o', binary], check=True)
        lines = subprocess.check_output([binary, '3', '99'], text=True).splitlines()
    rows = [tuple(map(int, t.split()[1:])) for t in lines]
    assert len(rows) == 313
    return rows


def decorations(ps, cut, excess, row=()):
    """Enumerate each multiset once, ordered by (p,j,k)."""
    x = len(row)
    if x == len(ps):
        if cut == 0:
            yield row
        return
    p = ps[x]
    for j in range(max(0, p-len(ps)+1), min(p, cut)+1):
        for k in range(j, min(13-p+j, 3+excess)+1):
            if row and row[-1] > (p, j, k):
                continue
            rem = excess-max(0, k-3)
            if cut-j <= 3*(len(ps)-1-x)+rem:
                yield from decorations(ps, cut-j, rem, row+((p, j, k),))


@cache
def bits(mask):
    return tuple(x for x in range(mask.bit_length()) if mask >> x & 1)


@cache
def bounds(ps):
    # Peeling.md and Tight.md applied to every nonempty subset.
    cuts = []
    for sub in range(1, 1 << len(ps)):
        s = bits(sub)
        cap = sum(ps[i]-5 for i in s) - int(
            all(ps[i] != 5 for i in s) and sum(ps[i] == 6 for i in s) < 3)
        if len(s)**2//3 > cap:
            cuts.append((s, sub, 2*cap))
    return cuts


@cache
def admissible(M, ps):
    # No edge has adjacent common neighbours.
    for x, ns in enumerate(M):
        for y in bits(ns):
            if y > x:
                common = ns & M[y]
                for z in bits(common):
                    if M[z] & common:
                        return False
    for s, sub, cap in bounds(ps):
        if sum((M[x] & sub).bit_count() for x in s) > cap:
            return False
    return True


def graphs(mix):
    """Marked mixed graphs. Interchangeable unprocessed vertices are twins
    with respect to all decisions so far, including their (p,j,k) labels."""
    ps = tuple(t[0] for t in mix)
    M = [0]*len(mix)
    left = [p-j for p, j, k in mix]

    def extend():
        pos = sorted((i for i in range(len(M)) if left[i]), key=left.__getitem__,
                     reverse=True)
        if not pos:
            if admissible(tuple(M), ps):
                yield tuple(M)
            return
        x, *rest = pos
        d = left[x]
        if d > len(rest):
            return
        # Choose an initial segment among equivalent vertices.
        prev = {}
        first = {}
        for y in rest:
            label = mix[y], M[y]
            first[y] = prev.get(label, y)
            prev[label] = y
        left[x] = 0
        for S in combinations(rest, d):
            if any(first[y] not in S for y in S):
                continue
            for y in S:
                M[x] |= 1 << y
                M[y] |= 1 << x
                left[y] -= 1
            yield from extend()
            for y in S:
                M[x] ^= 1 << y
                M[y] ^= 1 << x
                left[y] += 1
        left[x] = d

    yield from extend()


@cache
def outside_loss(hits, marked, size, alpha):
    # Minimise over the number of singles. With s fixed, maximise the
    # number r of repeated positions to obtain a lower bound.
    return min(30*(2*(hits-s)-3*min(size-s, (hits-s)//2))
               + alpha*max(0, marked-hits+s)
               for s in range(min(size, hits)+1)
               if s == hits or (s < size and hits-s >= 2))


@cache
def price(k, ds=(), alpha=12):
    j = len(ds)
    w = sum(ds)
    inside = sum(30*(max(0, d-1)+max(0, d-2))+alpha*(d == 1) for d in ds)
    best = min(outside_loss(9*k-a-b-w, 9*j-a-w, 25-k, alpha)
               + inside + 60-60*k+30*(a+b)
               for a, b in product(range(j+1), range(k-j+1)))
    return max(best, (60, 0, 0, 78)[min(k, 3)])


@cache
def overflow(last, extra, lo=4):
    if not last:
        return None if extra else (0, ())
    best = None
    for k in range(lo, min(13, 4+extra//last)+1):
        rest = overflow(last-1, extra-k+4, k)
        if rest is not None:
            pair = price(k)+rest[0], (k,)+rest[1]
            best = pair if best is None else min(best, pair)
    return best


def profile_rows(profiles, u, c, m):
    for row in profiles:
        H, a, b, d, n, L = row
        assert H == b+2*d+3*n+4*L and a+b+d+n+L == 42 and L+99-H <= 6
        R = 99-u-H
        if R < 0 or R > 9*L or (n+L == 15 and a+b >= 6) or c > 3*m+L+R:
            continue
        yield tuple(row), R


def pure_options(hist, rows):
    for row, R in rows:
        H, a, b, d, n, L = row
        a, b, d, n, L, R = [x-y for x, y in zip((a,b,d,n,L,R), hist)]
        if min(a,b,d,n,L,R) < 0:
            continue
        pair = overflow(L, R)
        if pair is not None:
            z, ks = pair
            cost = z+60*a+78*n
            yield cost, row, (a,b,d,n)+tuple(ks.count(i) for i in range(4,14))


def hist(mix):
    ks = [k for p,j,k in mix]
    return tuple(ks.count(i) for i in range(4)) + (
        sum(k>=4 for k in ks), sum(max(0,k-4) for k in ks))


def induced(L, W):
    return tuple(sum(1 << i for i, y in enumerate(W) if L[x] >> y & 1) for x in W)


def odd_links(p):
    """An induced shortest odd cycle followed by independent additions."""
    def extend(L):
        t = len(L)
        if t == p:
            if all(L):
                yield L
            return
        for mask in range(1 << t):
            if all(not mask & L[i] for i in bits(mask)):
                new = tuple(a | ((mask >> i & 1) << t) for i, a in enumerate(L))
                yield from extend(new+(mask,))
    for s in range(5, p+1, 2):
        yield from extend(tuple((1 << ((i-1) % s)) | (1 << ((i+1) % s)) for i in range(s)))


@cache
def unique_links(p):
    def canonical(L):
        classes = defaultdict(list)
        for x, s in enumerate(L):
            classes[s.bit_count()].append(x)
        return min(induced(L, sum(order, ())) for order in product(
            *(permutations(classes[d]) for d in sorted(classes))))
    return tuple(sorted(set(map(canonical, odd_links(p)))))


@cache
def templates(p, j):
    """Map a labelled induced graph on the p-j mixed neighbours to
    achievable pairs (common active counts, active induced degrees)."""
    by_shape = defaultdict(set)
    for L in unique_links(p):
        for active in combinations(range(p), j):
            A = sum(1 << i for i in active)
            ds = tuple(sorted((L[i] & A).bit_count() for i in active))
            W = bits((1 << p)-1-A)
            for order in permutations(W):
                shared = tuple((L[x] & A).bit_count() for x in order)
                by_shape[induced(L, order)].add((shared, ds))
    return {key: sorted(val) for key, val in by_shape.items()}


@cache
def lowest(p, j, k, large):
    alpha = 30 if j == p else (12 if large else 15)
    return min(price(k, ds, alpha) for L in unique_links(p)
               for A in range(1 << p) if A.bit_count() == j
               for ds in [tuple(sorted((L[i] & A).bit_count() for i in bits(A)))])


def cycle_possible(mix):
    m = len(mix)
    twice = sum(p-j for p, j, k in mix)
    return m >= 5 and 10 <= twice <= m*(m-1)-10


def lower_bound(mix):
    large = cycle_possible(mix)
    return sum(lowest(p, j, k, large) for p, j, k in mix)


def candidates(D, u, f, g, h, profiles):
    m = f+g+h
    c = D-20-u
    rows = list(profile_rows(profiles, u, c, m))
    if not rows:
        return
    excess = max(row[-1]+R for row, R in rows)

    @cache
    def remainders(t):
        return sorted(pure_options(t, rows))

    for mix in decorations((5,)*f+(6,)*g+(7,)*h, c, excess):
        others = remainders(hist(mix))
        if others:
            lower = lower_bound(mix)
            yield others[0][0]+lower, mix, others


def get_edges(M):
    return tuple((x, y) for x in range(len(M)) for y in bits(M[x]) if x < y)


@cache
def on_cycles(M):
    cycles = 0
    for s in combinations(range(len(M)), 5):
        sub = sum(1 << x for x in s)
        if all((M[x] & sub).bit_count() == 2 for x in s):
            cycles |= sub
    return cycles


@cache
def choices(p, j, k, alpha, Y, sizes):
    return sorted((price(k, ds, alpha), shared, ds)
                  for shared, ds in templates(p, j).get(Y, ())
                  if all(s <= t for s, t in zip(shared, sizes)))


def join(mix, M, limit):
    m = len(M)
    cycles = on_cycles(M)
    domains = {}
    neighbours = [bits(s) for s in M]
    for x, (p, j, k) in enumerate(mix):
        W = neighbours[x]
        alpha = 30 if not W else (12 if cycles >> x & 1 else 15)
        Y = induced(M, W)
        sizes = tuple(mix[y][1] for y in W)
        rows = choices(p, j, k, alpha, Y, sizes)
        if not rows:
            return
        domains[x] = rows
    if sum(d[0][0] for d in domains.values()) >= limit:
        return
    edges = get_edges(M)
    triples = sum((M[x] & M[y]).bit_count() for x, y in edges)//3
    cut = sum(j for p, j, k in mix)
    need = 2*(cut+max(0,len(edges)-triples))
    best = None
    chosen = [None]*m
    adj = [[(y, i, neighbours[y].index(x)) for i, y in enumerate(W)]
           for x, W in enumerate(neighbours)]

    def assign(dom, paid, rank):
        nonlocal best, limit
        lb = paid+sum(q[0][0] for q in dom.values())
        if lb >= limit:
            return
        if not dom:
            if rank >= need:
                best = paid, edges, tuple(chosen)
                limit = paid
            return
        x = min(dom, key=lambda i: len(dom[i]))
        for z, shared, ds in dom[x]:
            if lb+z-dom[x][0][0] >= limit:
                break
            nxt = dom.copy()
            del nxt[x]
            for y, i, t in adj[x]:
                if y in nxt:
                    nxt[y] = [r for r in nxt[y] if r[1][t] == shared[i]]
                    if not nxt[y]:
                        break
            else:
                chosen[x] = shared, ds
                assign(nxt, paid+z, rank+sum(shared)+sum(ds))

    assign(domains, 0, 0)
    return best


def optimum(mix, limit):
    lower = lower_bound(mix)
    best = None
    for M in graphs(mix):
        if lower >= limit:
            break
        pair = join(mix, M, limit)
        if pair:
            best = pair
            limit = pair[0]
    return best


def minimum(D, u, f, g, h, profiles, limit=10**6):
    best = None
    for low, mix, rows in sorted(candidates(D, u, f, g, h, profiles)):
        if low >= limit:
            break
        pure, profile, hist0 = rows[0]
        result = optimum(mix, limit-pure)
        if result:
            mixed, edges, links = result
            limit = mixed+pure
            best = Witness(limit, profile, mix, edges, hist0, links)
    return best


def solve(D, u, m5, m6, m7, profiles):
    return minimum(D, u, m5, m6, m7, profiles, 2916-450*u+1)


def options(D, u, m5, m6, m7, profiles):
    """One cheapest witness per feasible (sorted mixed triples, profile)."""
    cap = 2916-450*u
    for low, mix, rows in candidates(D, u, m5, m6, m7, profiles):
        if low > cap:
            continue
        result = optimum(mix, cap+1-rows[0][0])
        if result:
            mixed, edges, links = result
            for pure, profile, hist0 in rows:
                if pure+mixed <= cap:
                    yield Witness(pure+mixed, profile, mix, edges, hist0, links)


@cache
def coarse(k, j, alpha):
    """Check110.cost with adjustable singleton coefficient, 12 or 15."""
    U = 25-k+(j if j >= 2 else 0)
    costs = []
    for a, b in product(range(j+1), range(k-j+1)):
        D, L = 9*k-a-b, 9*j-a
        h = max(0, D-U)
        costs.append(30*h+30*max(0, D-2*U)+alpha*max(0, L-2*h)
                     + 60-60*k+30*(a+b))
    return max(min(costs), (60, 0, 0, 78)[min(k, 3)])


def comparisons(key, rows):
    first = second = 10**6
    for _, mix, others in candidates(*key, rows):
        pure = others[0][0]
        alpha = 12 if cycle_possible(mix) else 15
        first = min(first, pure+sum(coarse(k, j, 12) for p, j, k in mix))
        second = min(second, pure+sum(coarse(k, j, alpha) for p, j, k in mix))
    return first, second


def verify(key, rows, result):
    D, u, f, g, h = key
    cost, profile, mix, edges, pure, links = result
    assert tuple(sorted(mix)) == mix and len(mix) == len(links)
    assert tuple(p for p, j, k in mix) == (5,)*f+(6,)*g+(7,)*h
    assert all(0 <= j <= p and j <= k <= j+13-p for p, j, k in mix)
    cut = D-20-u
    assert sum(j for p, j, k in mix) == cut
    assert len(pure) == 14 and min(pure) >= 0
    ks = [k for k, n in enumerate(pure) for _ in range(n)] + [k for p, j, k in mix]
    assert len(ks) == 42 and sum(ks) == 99-u
    assert profile in rows
    clipped = [min(4, k) for k in ks]
    assert profile == (sum(clipped),)+tuple(clipped.count(i) for i in range(5))
    assert clipped.count(3)+clipped.count(4) != 15 or sum(profile[1:3]) < 6
    M = [0]*len(mix)
    for x, y in edges:
        M[x] |= 1 << y
        M[y] |= 1 << x
    M = tuple(M)
    assert get_edges(M) == edges and admissible(M, tuple(p for p, j, k in mix))
    total = sum(price(k)*n for k, n in enumerate(pure))
    for x, (p, j, k) in enumerate(mix):
        nbrs = bits(M[x])
        assert len(nbrs) == p-j
        assert links[x] in templates(p, j)[induced(M, nbrs)]
        shared, ds = links[x]
        for y, a in zip(nbrs, shared):
            assert a == links[y][0][bits(M[y]).index(x)]
            assert a+(M[x] & M[y]).bit_count() >= 1
        alpha = 30 if not nbrs else (12 if on_cycles(M) >> x & 1 else 15)
        total += price(k, ds, alpha)
    assert total == cost
    hits = sum(sum(a)+sum(ds) for a, ds in links)//2
    triples = sum((M[x] & M[y]).bit_count() for x, y in edges)//3
    assert hits >= cut and hits+triples >= cut+len(edges)


def main():
    assert tuple(len(unique_links(p)) for p in (5, 6, 7)) == (1, 2, 16)
    rows = profiles()
    out = csv.writer(sys.stdout, lineterminator='\n')
    out.writerow('D u m5 m6 m7 cap coarse cycle cost pass profile mixed edges pure links'.split())
    excluded = []
    for key in keys():
        cap = 2916-450*key[1]
        result = minimum(*key, rows)
        assert result is not None
        verify(key, rows, result)
        a, b = comparisons(key, rows)
        assert a <= b <= result.cost
        if result.cost > cap:
            excluded.append(key)
            assert (a, b, result.cost, cap) == (2268, 2505, 2505, 2466)
        details = [json.dumps(t, separators=(',', ':')) for t in result[1:]]
        out.writerow([*key, cap, a, b, result.cost, int(result.cost <= cap), *details])
    assert len(excluded) == 6 and all(key[:2] == (40, 1) for key in excluded)


if __name__ == '__main__':
    main()
