"""Necessary marked boundary in a reduced host. See Peeling.md."""
from functools import cache
from itertools import combinations
import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")

# For each family block, q positions have link order >=8. At most eight
# such positions occur in the whole exterior at the endpoint.
def heavy(k, q):
    light = k-q
    rows = {}
    for h in range(8,14):
        for d in range(1,min(k,h+1)):
            j = h-d
            # An exceptional seven points to a centre of order at least nine.
            cap = 0 if h<9 or d<5 else d-4
            for u in range(min(light,cap)+1):
                # Count light neighbours sharing no external family triangle.
                ext = 0 if j==0 else (4 if h==8 else h-3) if j==1 else d
                z = max(0,d-(q-1)-ext-u)
                if u and u==d-4 and j<=2:
                    continue
                if u+z>light:
                    continue
                mode = min(2,j)
                key = (d,u,z,mode)
                rows[key] = min(rows.get(key,100),h+j)
    return rows


@cache
def bound(q,u):
    best=-100
    for a in range(min(4,q)+1):
        # a is the maximum number of high-order leaves in a special quartet.
        cap=q*q//3
        if a:
            n=q-a
            cap=min(cap,max(a*t+t*t//4+t*(n-t)+(n-t)**2//3 for t in range(n+1)))
        best=max(best,2*cap-u*(4-a))
    return best


@cache
def prices(k,q):
    """A capped lower bound for a block of size k with q high-order links."""
    if q==0 or k<=5:
        return ()
    light = k-q
    # Ordinary light positions pay 10, specials pay 9, charged positions 11.
    rows = heavy(k,q)
    dp = {(0,0,0,2):0}
    for i in range(q):
        nxt = {}
        for (D,U,Z,M),cost in dp.items():
            for (d,u,z,m),price in rows.items():
                if U+u+Z+z>light:
                    continue
                # Every remaining high-order position costs at least eight.
                if cost+price+8*(q-i-1)+9*light>=10*k:
                    continue
                state=(D+d,U+u,Z+z,min(M,m))
                if cost+price<nxt.get(state,1000):
                    nxt[state]=cost+price
        dp=nxt
    data={}
    for (D,U,Z,M),cost in dp.items():
        # D is the sum of internal degrees on the q positions.
        # L is the sum on the other k-q. All counts use family edges.
        if M<2 and D>(k-1)*q-(3-M)*max(0,8-M-light):
            continue
        low=max(5*U+3*Z+(light-U-Z),D-bound(q,U))
        high=min(4*light+U-Z,2*(k*k//3)-D)
        if low+((D-low)&1)>high:
            continue
        W=cost+10*light-U+Z
        W+=W&1
        J=max(0,(W-D-high+1)//2)
        data[J]=min(data.get(J,10*k),W)
    return tuple(sorted(data.items()))


@cache
def options(n,r):
    result=set()
    for k in range(1,n+1):
        for q in range(min(k,r)+1):
            for J,W in ((0,10*k), *prices(k,q)):
                J=max(J,W//2-k*k//3)
                for i in range(q,min(k,r)+1):
                    gain=min(7*k+6*i-W, k*(n-k)-J)
                    result.add((J,W,gain,n-k,r-i))
    return tuple(sorted(result))

def dense_cap(n,c):
    """Max internal edge count allowed by the dense cases for a cut <= c."""
    top=n*n//3
    if n==8 and c<19:
        return top-1
    if n==9 and c<18:
        return top-2
    if n>=11 and c<n+n//3:
        return top-3
    if n>=10 and c<2*n-(n+2)//3:
        return top-2
    if n>=10 and c<2*n:
        return top-1
    return top

@cache
def floor(n,r,c=600):
    """Lower bound on marked cut plus sum of marked degrees of n vertices."""
    assert 0<=r<=8 and 0<=n<=42
    if not n:
        return 0
    ans=1000
    for J,W,gain,k,t in options(n,r):
        if J>c:
            break
        if c+gain<0:
            continue
        nxt=floor(k,t,min(600,c+gain))
        if nxt//2-k*k//3<=c+gain:
            ans=min(ans,W+nxt)
    if ans>2*(c+dense_cap(n,c)) or ans>c+7*n+6*r:
        return 1000
    return ans


def verify_small():
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"closure43"))
    try:
        from mixed_rank import links
    finally:
        sys.path.pop(0)
    seen = []
    for h in (5,6,7):
        count=0
        for g in links(h):
            if min(map(len,g))<2:
                continue
            v=set(range(h))
            edges=[(i,j) for i,j in combinations(v,2) if i in g[j]]
            required=set()
            for mask in range(1<<(h-1)):
                uncut=[(i,j) for i,j in edges if ((mask>>i)^(mask>>j))&1==0]
                assert uncut
                if len(uncut)==1:
                    required.update(uncut[0])
            for mask in range(1<<h):
                outside={i for i in v if (mask>>i)&1}
                if not required<=outside:
                    continue
                count+=1
                inside=v-outside
                j=len(outside)
                zero=[i for i in inside if not g[i]&outside]
                assert h+j>=9
                if h+j==9:
                    assert h==7 and j==2 and len(zero)==1
                    x=zero[0]
                    p,t=outside
                    assert t in g[p] and g[x]==inside-{x}
                    for z in g[x]:
                        assert x in g[z] and len(g[z])==2 and len(g[z]&outside)==1
                elif zero:
                    assert h==7 and j==4 and len(zero)==1
        seen.append(count)
    assert seen==[1,20,1281]
    print('Small link placements', *seen)


def verify_dense():
    # Finite arithmetic in the minimum-degree induction of dense_cap.
    T=lambda n:n*n//3
    for n in range(9,43):
        assert T(n)-T(n-1)==2*n//3
        for deficit in range(1,2+int(n>=11)):
            edges=T(n)-deficit
            first=edges-T(n-1)
            for d in range(first,2*edges//n+1):
                missing=T(n-1)-(edges-d)
                if missing==0:
                    continue
                assert n-1>=(9 if missing==1 else 12)
                for a in range(1,n):
                    for b in range(a,n):
                        c=n-1-a-b
                        if c<b:
                            continue
                        omitted=a*b+b*c+c*a-(edges-d)
                        if omitted<=0:
                            continue
                        assert omitted<=2
                        if d<=c+1+omitted:
                            assert (n,d,a,b,c,omitted)==(11,6,3,3,4,1)
            # Lower bound on unaffected positions for a tripartite graph.
            for a in range(1,n):
                for b in range(a,n):
                    c=n-a-b
                    if c<b:
                        continue
                    omitted=a*b+b*c+c*a-edges
                    if omitted>=0:
                        unaffected=(n,n-c,a)[omitted]
                        assert unaffected>=(n-(n+2)//3 if deficit==1 else n//3)


if __name__=="__main__":
    verify_small()
    verify_dense()
    for n in range(1,16):
        low=next(c for c in range(13*n+1) if floor(n,8,c)<=2*(c+n*n//3))
        assert low==(5,9,12,15,17,18,19,19,17,16,14,11,8,5,3)[n-1]
        print(n,low,*(floor(n,8,c) for c in (12,13,14,15,20,22)))
    assert floor(10,8,14)==floor(10,8,15)==1000
