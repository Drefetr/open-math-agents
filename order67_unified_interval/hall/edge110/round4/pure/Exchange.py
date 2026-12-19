"""Exact local transfer tests for a labelled candidate. See Exchange.md."""
from itertools import combinations, product
from functools import cache
import json
import sys

if not __debug__:
    raise RuntimeError('Assertions must be enabled')
TABLE = {8:(17,(21,40)), 9:(13,(18,26,30)), 10:(8,(24,30,33,35)),
         11:(5,(22,26)), 12:(2,()), 13:(0,())}
P4 = {8:4, 9:8, 10:8, 11:6, 12:-28}
A = set(range(25))
Y = set(range(25,67))


@cache
def floor(d, extra=0, private=0, zmax=42):
    top, caps = TABLE[d]
    best = 1000
    for z in range(min(top-extra,zmax)+1):
        i = top-z-extra
        cap = caps[i] if i < len(caps) else d*min(5,14-d)
        q = 42-z
        best = min(best, 2*q+max(0,q-cap+private))
    return best


def labelled(graph):
    """Validate the input format, then check necessary conditions. No sufficiency claim."""
    G = [set(row) for row in graph]
    V = A|Y
    assert len(G)==67
    assert all(v not in G[v] and G[v]<=V and len(G[v])<=13 for v in V)
    assert all(v in G[w] for v in V for w in G[v])
    assert all(not G[y]&G[x] for y in Y for x in G[y])
    assert all(not G[v]&G[w]&G[x] for v in A for w in G[v] for x in G[v]&G[w])
    L = [row&A for row in G]
    D = [row&Y for row in G]
    d = list(map(len,L))
    t = list(map(len,D))
    sigma = [13-len(row) for row in G]
    bare = [{x for x in G[v] if not G[x]&G[v]} for v in range(67)]
    assert all(8<=len(L[v]-bare[v]) and d[v]<=12 for v in A)
    assert sum(len(L[v]-bare[v]) for v in A)==220
    B = sum(len(L[v]&bare[v]) for v in A)//2
    u = sum(sigma[v] for v in A)
    assert (B,u) in {(0,0),(1,0),(1,1),(2,0),(2,1)}
    K = sum(t[v] for v in A)
    assert K==sum(d[y] for y in Y)==105-2*B-u

    def extends(S,x):
        c = G[x]&S
        return not (c&bare[x]) and all(not G[z]&c for z in c)

    def score(S):
        counts = [len(S&L[y]) for y in Y]
        return sum(min(i+1,3) for i in counts if i)

    def independent(S):
        return all(not G[x]&S for x in S)

    def alpha_at_most(S,cap):
        # A failed test provides the actual independent users in the error.
        for a in combinations(S,cap+1):
            assert not independent(set(a)), ('exchange',v,drop,a)

    lower = surplus = bill = paired = 0
    for v in sorted(A):
        h = 13-d[v]
        s = sigma[v]
        T = G[v]
        O = V-T-{v}
        J = {x for x in A&O if extends(L[v],x)}
        Z = {y for y in Y if not G[y]&L[v]}
        z = len(Z)
        assert D[v]<=Z
        zero = {y for y in Z-D[v] if not G[y]&D[v]}
        assert len(zero)<=2*s
        single = used = 0
        for r in range(3):
            for drop in combinations(T,r):
                eligible = {x for x in O if extends(T-set(drop),x)}
                alpha_at_most(eligible,r+s)
                if r==1:
                    a, = drop
                    active = eligible&A&G[a]
                    credit = int(bool(active))
                    if s and any(y not in G[x] for x,y in combinations(active,2)):
                        credit = 2
                    pure = eligible&Y&G[a]
                    assert len(pure)+credit<=1+s
                    used += credit
                    single += len(pure)
        m = n = one = 0
        for y in D[v]:
            users = G[y]&(J|Z)
            for r in range(t[v]+1):
                for C in combinations(D[v],r):
                    assert sum((G[x]&D[v])<=set(C) for x in users)<=r+s
            n += len(G[y]&Z)
            m += len(G[y]&J)
            one += sum(G[x]&D[v]=={y} for x in G[y]&J)
        assert 2*(z-t[v]-len(zero))-(1+s)*t[v]+one <= n <= h*t[v]-m
        limit = ((h+3+s)*t[v]+2*len(zero)-one-m)//2
        assert z<=limit
        free = min(5,sum(len(L[v]&G[x])<=1 for x in J))
        W = score(L[v])
        best = floor(d[v],free,0,limit)
        for y in D[v]:
            F = J&G[y]
            private = sum(any(extends(L[v]-{a},x) for a in L[v]&G[x])
                          for x in L[y]-F-{v})
            assert len(F)<=h
            for r in range(len(F)+1):
                for add in combinations(F,r):
                    delta = score(L[v]|set(add))-W
                    if r:
                        saving = max(r-1,max(t[x] for x in add)-(14-d[v]-r))
                        assert delta<=2*sum(t[x] for x in add)-saving
                    a = private if d[v]+r>=9 else 0
                    best = max(best,floor(d[v]+r,len(F)-r,a,limit)-delta)
        assert W>=best
        lower += best-floor(d[v])
        surplus += W-floor(d[v])

        # Charge the actual excess over two and all private credits in both directions.
        counts = [len(G[y]&T) for y in Y&O]
        clip = sum(max(0,i-2) for i in counts)
        assert single==counts.count(1) and single+used<=(1+s)*len(T)
        assert len(zero)==counts.count(0)
        assert sum(counts)==2*(42-t[v])-2*len(zero)-single+clip
        paired += sum(counts)
        bill += 2*(42-t[v])-2*len(zero)-(1+s)*len(T)+used+clip

    price = X = weighted = oriented = 0
    for y in sorted(Y):
        k = d[y]
        x = max(0,k+t[y]-9)
        X += x
        weighted += k*x
        w = sum(d[z] for z in D[y])
        paths = sum(len(G[y]&G[v]) for v in A-L[y])
        assert paths==sum(d[v] for v in L[y])+w
        oriented += paths
        loss = sum(max(0,r-1)+max(0,r-2) for v in A
                   for r in [len(L[v]&L[y])])
        price += 8-11*(k>=3)-sum(P4[d[v]] for v in L[y])+4*loss
    assert paired==oriented
    offset = sum(d[v]*t[v] for v in A)+sum(
        d[y]*(9-d[y]-max(0,9-len(G[y]))) for y in Y)
    assert bill<=paired==weighted+offset
    N = sum(d[y]>=3 for y in Y)
    budget = 4*(659-22*(20+2*B))-11*N-sum(
        sigma[v]*(8*d[v]-P4[d[v]]) for v in A)
    assert price+4*lower<=price+4*surplus==budget
    return dict(B=B,u=u,K=K,X=X,weighted=weighted,weighted_floor=bill-offset,
                price4=price,gain4=4*lower,price_budget4=budget)


def selftest():
    assert [floor(i) for i in TABLE]==[52,63,75,84,96,113]
    for d,p in P4.items():
        assert (13-d)*(8*d-p)+88*(d-8)-4*floor(d)==92
    # Up to five users. Pad by unused singletons. The comparison on a large
    # group is triangle-free by the link condition, checked separately below.
    for labels in product(range(5),repeat=5):
        parts = sorted(({i for i,a in enumerate(labels) if a==j}
                        for j in set(labels)),key=len,reverse=True)
        if len(parts[0])>=3:
            assert 5-len(parts[0])<=2
            continue
        path = [i for g in parts for i in sorted(g)]
        edges = {frozenset((path[i-1],path[i])) for i in range(5)}
        assert all(frozenset(g) in edges for g in parts if len(g)==2)
        for tri in combinations(path,3):
            assert 1<=sum(frozenset(e) in edges for e in combinations(tri,2))<=2
    # Every degree and every possible position of one unit of slack.
    tested = 0
    for d in P4:
        h = 13-d
        for s in (0,1):
            t = h-s
            for z in range(t,TABLE[d][0]+1):
                for zero in range(min(z-t,2*s)+1):
                    for m in range(t*h+1):
                        for a in range(min(t*(1+s),m)+1):
                            lo = 2*(z-t-zero)-(1+s)*t+a
                            hi = h*t-m
                            assert (lo<=hi)==(2*z<=(h+3+s)*t+2*zero-m-a)
                            tested += 1
    print('group labels',5**5,'exchange arithmetic',tested)
    for d in P4:
        print('floor',d,*(floor(d,f) for f in range(6)))
    # Two separate unit-intersection users at degree nine.
    old = max(floor(9,1),floor(10)-10)
    assert old==66 and floor(9,2)==68
    print('two distinct one-anchor users',old,floor(9,2))


if __name__=='__main__':
    selftest()
    for path in sys.argv[1:]:
        with open(path) as f:
            print(json.dumps(labelled(json.load(f)),sort_keys=True))
