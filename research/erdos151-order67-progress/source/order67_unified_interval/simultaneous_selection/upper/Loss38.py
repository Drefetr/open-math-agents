"""Single-deletion test at e=38. See Upper40.md."""
PRICES = (
    (3, 1, 0, 0), (4, 1, 0, 0), (4, 1, 1, 0), (7, 0, 2, 1),
    (10, 0, 3, 1), (10, 1, 0, 1), (12, 3, 4, 0), (21, 0, 7, 3),
    (21, 1, 6, 3), (21, 2, 7, 2), (24, 1, 10, 4), (30, 1, 10, 2),
    (30, 2, 0, 3), (40, 3, 10, 3), (40, 7, 14, 3), (47, 1, 17, 6),
    (61, 5, 16, 5), (84, 11, 30, 6), (105, 19, 35, 5), (120, 2, 36, 15),
    (348, 14, 132, 51), (672, 26, 240, 87),
)

def lost_cap(eight):
    # (l,b) light and other lost neighbours of the current lost light.
    # (t,g,f) edges light-light, light-other and other-other among them.
    assert all(K>0 and min(A,B,D)>=0 for K,A,B,D in PRICES)
    cases=set()
    for code in eight.codes(8):
        G=[(code>>(9*i))&255 for i in range(8)]
        count=int.bit_count
        for S in range(256):
            if any(count(G[i])>3 or count(G[i]&S)>1 for i in range(8) if S>>i&1):continue
            l=count(S)
            t=sum(count(G[i]&S) for i in range(8) if S>>i&1)//2
            for H in range(256):
                if H&S:continue
                b=count(H)
                g=sum(count(G[i]&H) for i in range(8) if S>>i&1)
                f=sum(count(G[i]&H) for i in range(8) if H>>i&1)//2
                cases.add((l,b,t,g,f))
    n=0
    for c,z in [(c,13) for c in range(5,11)]:
        for a in range(c+1):
            r=c-a
            bound=4*c+a-z
            if min(c*c//3,a*a//3+a*r+min(r*(r+1)//4,3*r,r*(r-1)//2))<=bound:continue
            assert r>0
            for k in range(a*a//3+1):
                recs=[(l+2*b,t*(3*l-r-3),l*(2*b-a)-g,l*(2*l-r)-2*t)
                      for l,b,t,g,f in cases if l<r and b<=a and k<=f+(a*(a-1)-b*(b-1))//2]
                if not recs:continue
                assert any(all(r*(K*p-A*q-B*u-D*v) < 2*K*(bound+1-k)
                               for p,q,u,v in recs) for K,A,B,D in PRICES)
                n += 1
    print("Lost-set bounds", n)


def selection_cost(t, D):
    """Choose K with a terminating deletion costing at most K."""
    assert t in (28,34) and D>=38
    deficit = D-38
    if t==28:
        K,A,B,C = [(800,5,6,26), (950,6,7,11), (1000,7,8,9), (1056,5,6,0)][min(3,deficit)]
    else:
        K,A,B,C = (736,1,1,4) if deficit<=3 else (1056,5,6,0)
    # Upper charge for a candidate which fails to terminate cheaply.
    U = []
    for q in range(6):
        scores = []
        for y in range(q,6):
            for l in range(9+q):
                for n in range(9+q-l):
                    costly = 546+102*y-58*q > K
                    possible = any(8*c+2*(q+n)-2*(c*c//3)<=24
                                   for c in range(1+l+n,5))
                    if costly or possible:
                        scores.append(A*l+B*n-C*(y-q))
        U.append(max(scores)-(8*A if q==0 else 4*B if q==1 else 0))
    # Extreme distributions at fixed total excess 38 and order t.
    for p in range(1,6):
        for q in range(p):
            if q*t<=38<=p*t:
                assert (p*t-38)*U[q]+(38-q*t)*U[p]+(p-q)*C*deficit < 0
    return K
