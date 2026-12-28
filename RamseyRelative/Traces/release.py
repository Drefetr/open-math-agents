"""Control for Release.md on a fixed terminal signing. No Folkman oracle."""
from itertools import combinations, product

# Cone on two 5-cycles joined by the matching edge 0--1.
red = [(2*i, 2*i+1) for i in range(5)]
blue = [(0, 2), (3, 4), (0, 5), (1, 6), (7, 8), (1, 9)]
edges = red + blue
q = 11
x = 10
t = len(edges)
B = 2*q + t-1
bit = lambda i: 1 << i
full = bit(q)-1
T = [bit(x) | bit(u) | bit(v) for u,v in edges]


def splits(lo, hi):
    if hi-lo <= 1:
        return []
    m = (lo+hi)//2
    return [(bit(m)-bit(lo), bit(hi)-bit(m))] + splits(lo,m) + splits(m,hi)


def check_core():
    es = {tuple(sorted(e)) for e in edges}
    assert all(not all(e in es for e in combinations(abc, 2))
               for abc in combinations(range(x), 3))
    # A star in a side must hit all opposite edges to avoid a missed triangle.
    for old in [red,blue]:
        candidates = 0
        for a in range(bit(x)):
            if any(a & bit(u) and a & bit(v) for u,v in old):
                continue
            candidates += 1
            assert any(not a & (bit(u) | bit(v)) for u,v in edges if (u,v) not in old)
        print('Triangle-free stars, all miss a triangle:', candidates)
    tree = splits(0,t)
    # Marker bit = 1 and z bit = 2, masks specify their allowed presence.
    maxima = [[0]*4 for _ in range(2)]
    inds = [[S for S in range(bit(x)) if all(not (S & bit(u) and S & bit(v))
             for u,v in old)] for old in [red, blue]]
    for leaves in range(bit(t)):
        cost = leaves.bit_count() + sum(not (l & leaves and r & leaves) for l,r in tree)
        assert cost == t-1 + int(bool(leaves))
        forced = 0
        for i,tri in enumerate(T):
            if leaves & bit(i):
                forced |= tri
        # A marker with no leaf obstruction can be supplied whenever
        # its core vertex is absent. Optimise just the other core choices.
        for i,sets in enumerate(inds):
            best = max((S & forced).bit_count() for S in sets)
            base = cost + best + (full ^ forced).bit_count() + q
            for allow in range(4):
                loss = int(not allow & 1 and not forced & bit(x))
                loss += int(not allow & 2 and bool(forced & bit(x)))
                maxima[i][allow] = max(maxima[i][allow], base-loss)
    assert maxima == [[B-1,B,B,B]]*2
    print('Old heights allowing neither, p only, z only, both:', maxima)


def check_guards():
    # P is independent and complete to the guards, so it suffices
    # to check common guard counts without expanding P.
    p,w,z = q,2*q,3*q
    y = 4*q
    n = y+3*t-2
    H = [set() for _ in range(n)]

    def add(a,b):
        H[a].add(b)
        H[b].add(a)

    for u,v in edges:
        add(u,v)
    for u in range(x):
        add(x,u)
    for u in range(q):
        add(u,p+u)
        add(w+u,z+u)
        for i,tri in enumerate(T):
            if tri & bit(u):
                add(y+i,p+u)
                add(y+i,w+u)
    for j,pair in enumerate(splits(0,t)):
        for s,leaves in enumerate(pair):
            for i in range(t):
                if leaves & bit(i):
                    add(y+i,y+t+2*j+s)
    assert {tuple(sorted([u,v,a])) for u in range(n) for v in H[u]
            for a in H[u] & H[v]} == {tuple(sorted([x,u,v])) for u,v in edges}
    for h in [1,2,5,19]:
        rows = [set() for _ in H]
        count = 0
        for u in range(n):
            for v in range(u,n):
                if v in H[u]:
                    continue
                k = h if u < q and v == z+u else 2*h+1
                for a in (u,v):
                    rows[a].update(range(count,count+k))
                count += k
        cheap = [v for v in range(n) if v != x and v not in H[x]
                 and len(rows[x] & rows[v]) <= h]
        assert cheap == [z+x]
        released = rows[x] & rows[z+x]
        assert len(released) == h and not (rows[x]-released) & (rows[p+x] | rows[z+x])
        assert z+x not in H[p+x]
        assert min(map(len,rows)) > h
        print('h, guards in one copy, affordable nonedge endpoint:', h,count,cheap)
    for h,d in product(range(1,5), range(1,6)):
        for budgets in product(range(h+2), repeat=d):
            poor = [b for b in budgets if b < h]
            assert all(u+v < 2*h+1 for u,v in combinations(poor,2))
            assert sum(B if b >= h else B+1 for b in budgets) == d*B+len(poor)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    check_core()
    check_guards()
