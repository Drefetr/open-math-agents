"""Finite controls for the 13-pivot paper proofs. Run with assertions on."""
from itertools import combinations, product
from collections import Counter

assert __debug__
EDGES = ("xy", "yz", "xv", "zv", "yt", "uv", "vw", "wt", "tu")
SITES = "xyzuvwt"
ADJ = [(SITES.index(i), SITES.index(j)) for i, j in EDGES]
SETS = [I for k in range(2, 8) for I in combinations(range(7), k)
        if all(i not in I or j not in I for i, j in ADJ)]
assert Counter(map(len, SETS)) == {2: 12, 3: 6, 4: 1}


def bits(x):
    while x:
        yield x & -x
        x &= x-1


def domains(n):
    pts = [1 << i for i in range(n)]
    pairs = list(combinations(pts, 2))
    for mask in range(1 << len(pairs)):
        N = {x: 0 for x in pts}
        for j, (x, y) in enumerate(pairs):
            if mask >> j & 1:
                if N[x] & N[y]:
                    break
                N[x] |= y
                N[y] |= x
        else:
            free = [x for x in range(1 << n)
                    if all(not N[y] & x for y in bits(x))]
            b = max(x.bit_count() for x in free)
            if b >= 3:
                yield N, free, b


def small(n):
    total = Counter()
    for N, free, b in domains(n):
        total['graphs'] += 1
        full = (1 << n) - 1
        rank = {x: max(I.bit_count() for I in free if not I & x)
                for x in range(full+1)}
        nears = [x for x in free if x.bit_count() == b-1]
        tr = [x for x in free if rank[x] < b]
        shores = [(x, y) for x in tr for y in tr if rank[x | y] <= b-2]

        def direct(rows):
            if any(R not in free for R in rows):
                return False
            if any(rows[i] & rows[j] for i, j in ADJ):
                return False
            for sites in SETS:
                occupied = 0
                for i in sites:
                    occupied |= rows[i]
                if rank[occupied]+len(sites) > b+1:
                    return False
            return True

        if n <= 4:
            tops = [i for i in free if i.bit_count() == b]
            for Y, T in product(tr, repeat=2):
                if Y & T:
                    continue
                for R in free:
                    if R & (Y | T) or Y | R not in free:
                        continue
                    for q in bits(R):
                        for U in free:
                            if U & T:
                                continue
                            ok = (all(i & U for i in tops if i & q)
                                  and all(i & U for i in nears if not i & (Y | R))
                                  and all(i & (U & ~q) for i in nears
                                          if i & q and not i & (T | Y | (R & ~q))))
                            assert ok == direct((N[q], Y, (T & ~N[q]) | q, U, 0, Y | R, T))
                            total["relaxed"] += 1

        for a, u in shores:
            # Exterior projections of independent b-sets of K.
            proj = [I for I in free for S in ((), (a,), (u,), (a, u))
                    if I.bit_count()+len(S) == b and not any(I & r for r in S)]
            joint = [all(x & I for I in proj) for x in range(full+1)]
            for d, y in shores:
                if d & y or a & y or u & d:
                    continue
                total["tuples"] += 1
                F = [i for i in nears if not i & (a | d)]
                G = [i for i in nears if not i & (u | y)]
                Z = [z for z in free if not z & y]
                W = [w for w in free if not w & d]
                goodZ = [z for z in Z if all(z & i for i in F)]
                goodW = [w for w in W if all(w & i for i in G)]
                for z, w in product(Z, W):
                    answer = direct((a, y, z, u, 0, w, d))
                    assert answer == (z in goodZ and w in goodW and joint[z | w])
                    total["direct"] += 1
                for q, nq in N.items():
                    if q & (a | d) or nq & y:
                        continue
                    if q & u and not (q & y and not (d & ~a or y & ~u)):
                        continue
                    total["nested" if q & u else "ordinary"] += 1
                    fulltest = any(joint[z | w] for z in goodZ if nq & ~z == 0
                                   for w in goodW if w & q)
                    nn = 0
                    for j in bits(nq):
                        nn |= N[j]
                    rz = next((z for z in Z if not z & nn and
                               all(z & i for i in F if q & i)), None)
                    rw = next((w for w in goodW if not w & nq), None)
                    assert fulltest == (rz is not None and rw is not None)
                    if fulltest:
                        assert direct((a, y, nq | rz, u, 0, rw | q, d))
                    else:
                        total["rejected"] += 1
                if F and G:
                    for e, ne in N.items():
                        if any(not I & e for I in F+G):
                            continue
                        total["common"] += 1
                        assert not e & (a | u | d | y)
                        for Y, U in ((y, u), (u, y)):
                            if not ne & Y:
                                assert direct((ne, Y, (d & ~ne) | e, U, 0, Y | e, d))
                                total["repair"] += 1
    print(f"order {n}", dict(sorted(total.items())))


if __name__ == "__main__":
    for order in (3, 4, 5):
        small(order)
