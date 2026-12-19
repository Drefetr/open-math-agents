"""Integer verifier for simultaneous exchange prices with marked crossings."""
import csv
from itertools import combinations_with_replacement
from pathlib import Path


def floor(a, d, U, V):
    z, caps = {8: (17, (21, 27)), 9: (13, (18, 26, 30)),
               10: (8, (24, 30, 33, 35)), 11: (5, (22, 26)),
               12: (2, ()), 13: (0, ())}[d]
    return min(U*max(q, 2*q - (caps[i] if i < len(caps) else d*min(5, 14-d))) + V*q
               for i in range(z+1) for q in [67-a-z+i])


def constraints(a, U, V, zero):
    """Return the local left coefficients of (p8..p12,R,g,t,s,C,A9..A12,b) and RHS times 60."""
    f = {d: floor(a, d, U, V) for d in range(8, 14)}

    def pay(d, partners):
        pts = sorted(partners, reverse=True)
        return (60//(13-d))*max(f[d+k]-f[d]-(U+V)*sum(13-p for p in pts[:k])+V*int(k==2)
                                for k in range(min(len(pts), 13-d)+1))

    for k in range(6):
        for ds in combinations_with_replacement(range(8, 13), k):
            count = tuple(ds.count(d) for d in range(8, 13))
            D = sum(ds)
            for j in range(k+1):
                cap = a-k+(j if j >= 2 else 0)
                h = max(0, D-cap)
                marked = sum(ds[:j])

                def loss(bound=0, triples=0):
                    eta = max(h, bound)
                    T = max(triples, D-2*cap)
                    M = max(0, marked-eta if j == 1 else marked-2*eta+T)
                    return 60*V*eta + 24*V*M + 60*U*T

                cost = loss()
                if k == 2 and j <= 1:
                    x, y = ds
                    cost = min(loss(2), loss()+pay(x, [y])+pay(y, [x]))
                    if not zero:
                        for blocked in (1, 2, 3):
                            bad = [p for i, p in enumerate(ds) if blocked >> i & 1]
                            if min(bad) < 9:
                                continue
                            alpha = tuple(-bad.count(d) for d in range(9, 13))
                            available = sum(pay(ds[1-i], [p]) for i,p in enumerate(ds)
                                            if not (blocked >> i & 1))
                            yield (*count, -1, j, 0, 0, 0, *alpha, 0), loss(1)+available
                if k == 3 and j <= 2 and zero:
                    def trial(mask):
                        blocked = mask.bit_count()
                        extra = sum(pay(d, [p for l, p in enumerate(ds) if l != i and
                                            not (mask >> (3-i-l) & 1)])
                                    for i, d in enumerate(ds))
                        if j == 2:
                            # The bare partner may be either of the three.
                            def via(b):
                                return sum(pay(d, [ds[b]]) for i, d in enumerate(ds)
                                           if b != i and not (mask >> (3-i-b) & 1)) + max(
                                    pay(ds[b], [p]) if b != i and not (mask >> (3-i-b) & 1) else 0
                                    for i, p in enumerate(ds))
                            extra = min(via(b) for b in range(3))
                        return extra+min(loss(2*blocked), loss(2+blocked, 1), loss(4, 2))
                    cost = min(trial(mask) for mask in range(8))
                yield (*count, -1, j, 0, 0, 0, 0, 0, 0, 0, 0), cost

    for d in range(8, 13):
        for k in (6, 13):
            yield (*(k*int(i == d) for i in range(8, 13)), -1, k, 0, 0, 0, 0, 0, 0, 0, 0), 60*V*(k*d-a)
    for d in range(8, 14):
        for w in range(14-d):
            out = 13-d-w
            for b in range(1 if zero else d-7):
                alpha = tuple(out*int(d==i and b>0) for i in range(9, 13))
                yield (*(-out*int(i == d) for i in range(8, 13)), 0, 0, d-8-b, w, -1,
                       *alpha, b), 60*(f[d]-out*(U+V)*d)


def cuts():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    with Path(__file__).with_suffix('.csv').open() as src:
        rows = csv.reader(src)
        assert next(rows) == 'a zero U V p8 p9 p10 p11 p12 R g t s C A9 A10 A11 A12 b'.split()
        out = []
        for row in rows:
            a, zero, U, V, *coef = map(int, row)
            assert 25 <= a <= 33 and zero in (0, 1) and len(coef) == 15
            R, g, t, s, C, *alpha, b = coef[5:]
            assert min(U, V, R, g, s, *alpha, b) >= 0 and t > 0
            for left, right in constraints(a, U, V, zero):
                assert 60*sum(x*y for x, y in zip(coef, left)) <= right, (row, left, right)
            beta = 0 if zero else 2*b
            assert beta >= 0
            out.append((a, t, beta, s, g, a*C+(67-a)*R, zero))
    return out


if __name__ == '__main__':
    print(len(cuts()), 'crossing prices checked')
