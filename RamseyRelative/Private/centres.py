"""Controls for Centres.md. Python 3.10+, standard library."""
from itertools import combinations, product
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from glue import graph, simple_tf, vertices
from Folding.critical import independent

v, p, R, B = 0, 1, (2, 3), (4, 5)
W = R+B
cross = list(product(R, B))
base = [{(v, w) for w in shore} for shore in (R, B)]
for k, (a, c) in enumerate(cross):
    z = int(a-2 == c-4)
    base[z].add((a, c))
    base[1-z].update([(a, 6+k), (c, 6+k)])
rim = [(6+i, 6+j) for i, j in combinations(range(4), 2) if set(cross[i]) & set(cross[j])]


def mask(I):
    return sum(1 << i for i in I)


def scan(extra):
    """Add an optional private opposite-colour witness at each link vertex."""
    n = 14 if extra else 10
    fresh = [set(u) for u in base]
    if extra:
        for w in W:
            k = next(i for i, e in enumerate(cross) if w in e and (w, 6+i) in fresh[w%2])
            fresh[1-w%2].update([(w, 8+w), (6+k, 8+w)])
    P = ((1 << n)-1) ^ 63
    # Marking and safety here are ambient, on these n vertices.
    count = Counter()
    for cols in product([-1, 0, 1], repeat=4):
        side = [f | {e for e, i in zip(rim, cols) if i == d} for d, f in enumerate(fresh)]
        for pcode in product([-1, 0, 1, 2], repeat=4):
            sets = [f | {(p, i) for i, k in enumerate(pcode, 6) if k == d} for d, f in enumerate(side)]
            bare = {(v, p)} | {(p, i) for i, k in enumerate(pcode, 6) if k == 2}
            edges = bare | sets[0] | sets[1]
            G = graph(n, edges)
            if any(G[i] & G[j] for i, j in bare) or any(not G[i] & G[j] for i, j in edges-bare):
                continue
            sides = [graph(n, bare | u) for u in sets]
            if not all(simple_tf(H) for H in sides):
                continue
            assert all(independent(G, G[i] & G[j]) for i, j in edges)
            count['hosts'] += 1
            # Maximum subset avoiding bare edges and triangles.
            forbidden = [mask(e) for e in bare]
            forbidden.extend((1 << i) | (1 << j) | (1 << k) for i, j in edges
                             for k in vertices(G[i] & G[j]) if k > j)
            safe = [0]
            for i in range(n):
                tests = [r ^ (1 << i) for r in forbidden if r.bit_length() == i+1]
                safe += [s | (1 << i) for s in safe if all(s & r != r for r in tests)]
            b = max(map(int.bit_count, safe))-1
            sparse = []
            for h, H in enumerate(sides):
                K = sides[1-h]
                x = {w: next(q for q in range(6, 10) if H[w] >> q & 1) for w in W}
                y = {w: next(q for q in range(6, 10) if K[w] >> q & 1) for w in W}
                rows = {w: H[w] & P for w in W}
                support = {w: rows[w] & ~(1 << x[w]) | (1 << y[w]) |
                           (K[w] & K[x[w]] & P) for w in W}
                U = {}
                for shore, other in [(R,B), (B,R)]:
                    U[shore] = support[shore[0]] | support[shore[1]]
                    assert not U[shore] & (rows[other[0]] | rows[other[1]])
                allU = U[R] | U[B]
                deck = [s << 6 for s in range(1 << (n-6)) if independent(H, s << 6)]
                thin = False
                for I in deck:
                    size = I.bit_count()
                    assert size <= b
                    if size == b:
                        count['top'] += 1
                        assert all(I & support[w] for w in W)
                        assert all((I & u).bit_count() >= 2 for u in U.values())
                        if (I & allU).bit_count() == 2:
                            count['thin_top'] += 1
                            assert all(I >> z & 1 for z in range(6,10))
                            assert all(K[i] >> j & 1 for i, j in rim)
                    if size == b-1:
                        count['near'] += 1
                        assert all(I & u for u in U.values())
                        if (I & allU).bit_count() == 1:
                            thin = True
                            count['thin_near'] += 1
                            z, = vertices(I & allU)
                            assert z in set(y.values())
                            assert all(I >> q & 1 and K[q] >> z & 1 for q in set(x.values()))
                    if size == b-2 and not I & allU:
                        count['lower'] += 1
                        assert any(I >> q & 1 for q in set(x.values()))
                        if not I & H[p]:
                            count['lower_off_p'] += 1
                            assert all(I >> q & 1 for q in set(x.values()))
                sparse.append(thin)
                if not thin:
                    for I in deck:
                        if I.bit_count() == b-2 and not I & allU:
                            count['frozen'] += 1
                            assert all(H[q] & I for q in vertices(P & ~I))
                            for T in deck:
                                if T & I:
                                    continue
                                cost = sum(bool(H[q] & T) for q in vertices(I))
                                bound = 2
                                if (T & allU).bit_count() < 3 or any(not T & u for u in support.values()):
                                    bound = 1
                                if (T & allU).bit_count() < 2 or any(not T & u for u in U.values()):
                                    bound = 0
                                assert T.bit_count() - cost <= bound
            assert not all(sparse)
    print('With private witnesses', extra, sorted(count.items()))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    scan(False)
    scan(True)
