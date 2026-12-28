"""One auxiliary rank for two seeded rows. Python 3.10+, standard library."""
from itertools import combinations, permutations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'Private'))
from pivot import graph, independent, profile, simple_tf, vertices
from seven import direct, labels, mask
from centres import R, B, v, p, base, rim, mask as bits


def closed(j, s):
    result = s
    for i in vertices(s):
        result |= j[i]
    return result


def duality(n):
    pairs = list(combinations(range(n), 2))
    f = (1 << n) - 1
    total = passed = small = 0
    for code in range(1 << len(pairs)):
        j = graph(n, (pairs[i] for i in vertices(code)))
        if not simple_tf(j):
            continue
        rank, sets = profile(j)
        b = rank[-1]
        deck = [(s, closed(j,s)) for s in sets]
        for paid in range(f+1):
            total += 1
            has = any(rank[nb & ~paid] < x.bit_count() for x, nb in deck)
            assert has == (rank[f ^ paid] < b)
            if has:
                passed += 1
                small += any(rank[nb & ~paid] < x.bit_count() < b for x,nb in deck)
            else:
                witness = next(i for i in sets if not i & paid and i.bit_count() == b)
                assert all((witness & nb).bit_count() >= x.bit_count() for x,nb in deck)
    print('Order, auxiliary tests, passed, smaller witnesses', n, total, passed, small)


def hosts():
    # Exactly the signed ten-vertex family in Bipartite/support.py.
    P = bits(range(6, 10))
    count = cases = near = lower = required = 0
    for cols in product([-1, 0, 1], repeat=4):
        for pc in product([-1, 0, 1, 2], repeat=4):
            bare = {(v,p)} | {(p,i) for i,j in enumerate(pc,6) if j == 2}
            sides = [bare | f | {e for e,j in zip(rim,cols) if j == k}
                     | {(p,i) for i,j in enumerate(pc,6) if j == k}
                     for k,f in enumerate(base)]
            edges = sides[0] | sides[1]
            G = graph(10, edges)
            if any((e in bare) == bool(G[e[0]] & G[e[1]]) for e in edges):
                continue
            H = [graph(10,s) for s in sides]
            if not all(map(simple_tf, H)):
                continue
            assert all(independent(G, G[i] & G[j]) for i,j in edges)
            forbidden = [bits(e) for e in bare] + [
                bits((i,j,h)) for i,j in edges for h in vertices(G[i] & G[j]) if h > j]
            safe = [0]
            for i in range(10):
                tests = [z ^ (1 << i) for z in forbidden if z.bit_length() == i+1]
                safe += [s | (1 << i) for s in safe if all(s & t != t for t in tests)]
            b = max(map(int.bit_count,safe))-1
            count += 1
            for J,O in permutations(H):
                for a,ap in [*permutations(R), *permutations(B)]:
                    c, = [i for i in (B if a in R else R) if (O[a] >> i) & 1]
                    pay = (J[a] | J[c]) & P
                    E = J[p] & P
                    candidates = O[ap] & O[c] & P
                    assert independent(G, candidates)
                    cases += 1
                    # H on P-pay plus the actual a' label. Directly verify both rank lists.
                    for code in range(16):
                        i = code << 6
                        if i & pay or not independent(J,i):
                            continue
                        for extra in (0, 1):
                            s = i | (extra << ap)
                            if not independent(J,s):
                                continue
                            assert s.bit_count() <= b-1
                            if s.bit_count() < b-1:
                                continue
                            if extra:
                                lower += 1
                                if not i & E:
                                    required += 1
                                    assert i & candidates
                            else:
                                near += 1
                                assert i & E
    print('Signed hosts, directions, near, lower, lower needing a centre',
          count, cases, near, lower, required)


def example():
    j = graph(9, [(0,7),(1,3),(1,5),(2,3),(2,6),(3,8),(4,5),(5,7),(6,8)])
    rank,sets = profile(j)
    f,b = 511,5
    assert rank[f] == b and simple_tf(j)
    a,ap,d,dp,e = map(mask, ['124','58','4','58','04'])
    assert all(i in sets and rank[f^i] < b for i in (a,ap,d,dp))
    assert not a&dp and not ap&d and e in sets
    for i in (a|ap, d|dp, a|d|e, ap|dp|e):
        assert rank[f&~i] <= b-2
    assert not any(not i&(a|ap) and rank[f^i] < b for i in sets)
    tops = [labels(i) for i in sets if i.bit_count()==b]
    near = [labels(i) for i in sets if i.bit_count()==b-1 and not i&(a|d)]
    lower = [labels(i) for i in sets if i.bit_count()==b-2 and not i&(a|ap|d)]
    assert tops == ['01248','12478'] and near == ['0356'] and lower == ['036','367']
    x = mask('36')
    k = a|d|x
    assert closed(j,x)&~k == mask('8')
    for q in vertices(x):
        assert closed(j,1<<q)&~k
    direct(j, (a,mask('0'),ap,a,mask('7'),d|x,ap), b)
    print('Abstract example tops, near, lower, witness', tops, near, lower, labels(x))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    for n in (3,4,5):
        duality(n)
    hosts()
    example()
