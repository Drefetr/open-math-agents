"""Controls for Gadget.md. Python 3.10+, standard library."""
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'Private'))
from pivot import graph, profile, independent, simple_tf, vertices, output


def subs(s):
    i = s
    while True:
        yield i
        if not i:
            break
        i = (i-1) & s


def nbr(j, x):
    mask = 0
    for i in vertices(x):
        mask |= j[i]
    return mask


def deficiency(n):
    edges = list(combinations(range(n), 2))
    f = (1 << n)-1
    counts = [0]*4
    for flag in range(1 << len(edges)):
        j = graph(n, [edges[q] for q in vertices(flag)])
        ranks, sets = profile(j)
        r = ranks[f]
        d = max(x.bit_count()-nbr(j,x).bit_count() for x in sets)
        assert d >= 2*r-n and d >= 0
        counts[0] += 1
        for x in sets:
            m = nbr(j,x)
            if d != x.bit_count()-m.bit_count():
                continue
            counts[1] += 1
            def match(left, available):
                if not left:
                    counts[2] += 1
                    for s in sets:
                        assert (available & ~s).bit_count() + s.bit_count() <= r
                        counts[3] += 1
                    return 1
                a = left & -left
                k = a.bit_length()-1
                return sum(match(left ^ a, available ^ (1 << i))
                           for i in vertices(available & j[k]))
            assert match(m, x) > 0
    print('Order, graphs, maximizers, matchings, traces', n, *counts)


def core(ranks, q):
    return sum(1 << i for i in vertices(q) if ranks[q ^ (1<<i)] < ranks[q])


def check(n):
    counts = [0]*6
    edges = list(combinations(range(n), 2))
    f = (1<<n)-1
    for flag in range(1 << len(edges)):
        j = graph(n,[edges[q] for q in vertices(flag)])
        if not simple_tf(j):
            continue
        ranks, sets = profile(j)
        b = ranks[f]
        if b < 3:
            continue
        top = [i for i in sets if i.bit_count() == b]
        near = [i for i in sets if i.bit_count() == b-1]
        lower = [i for i in sets if i.bit_count() == b-2]
        rows = [i for i in sets if ranks[f^i] < b]
        # The projection inequalities depend on the anchor union alone.
        unions = {}
        for a,h in product(rows,repeat=2):
            if ranks[f^(a|h)] <= b-2:
                unions[a|h] = a,h
        for B,(a,h) in unions.items():
            z = f^B
            delta = b-ranks[B]
            if delta == 0:
                continue
            counts[0] += 1
            support = 0
            for i in top + near + lower:
                if (B&i).bit_count() == ranks[B]:
                    support |= i&z
            d = core(ranks,B)
            assert d.bit_count() >= 2*ranks[B]-B.bit_count()
            assert not nbr(j,d)&support
            assert ranks[support]+d.bit_count() <= b
            lows = [i for i in lower if not i&B]
            if any(not i&B for i in rows):
                continue
            counts[1] += 1
            for l in subs(z):
                q = f^l
                if ranks[q]!=b-1 or any(ranks[q|(1<<i)]!=b for i in vertices(l)):
                    continue
                c = core(ranks,q)
                assert not c&nbr(j,l)
                assert c.bit_count() >= 2*(b-1)-q.bit_count()+nbr(j,c).bit_count()
                counts[2] += 1
                for y in subs(l):
                    v = l^y
                    if not independent(j,y) or not independent(j,v):
                        continue
                    counts[3] += 1
                    for t in subs(c):
                        k = (c^t)|y
                        passed = (ranks[f&~(v|t)]<b and ranks[f&~k]<b-1
                                  and ranks[z&~k]<b-2)
                        required = (all(i & t for i in top if not i & v)
                                    and all(i & (c^t) for i in near+lows if not i & y))
                        assert passed == required
                        if passed:
                            counts[4] += 1
                            counts[5] += bool(lows)
                            output(j,(a,y,h,k,v,k,t),b)
    print('Order, unions, blocked, minimal, splits, outputs, nonempty lower',n,*counts)


def connected(m):
    d = (1<<m)-1
    r = ((1<<(m-2))-1)<<m
    y = 1<<(2*m-2)
    v = 1<<(2*m-1)
    a = 1
    z = r|y|v
    j = graph(2*m, [(i,k) for i,k in product(vertices(r),vertices(d|v))]
                   + [(2*m-2,2*m-1)])
    ranks, sets = profile(j)
    b = m+1
    assert simple_tf(j) and ranks[-1]==b
    assert [i for i in sets if i.bit_count()==b]==[d|y,d|v]
    assert [i for i in sets if not i & d and i.bit_count()==b-2]==[r|y]
    assert core(ranks,d|r)==d
    k = (d^a)|y
    output(j,(a,y,d^a,k,v,k,a),b)
    print('Connected family: exterior, cap, output order',2*m,b+1,2*m+7)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    for n in [4,5,6]:
        deficiency(n)
        check(n)
    for m in [3,4,5]:
        connected(m)
