"""H39-P. Integer verification of joint prices. All prices are in Vectors.json."""
import json
from functools import lru_cache
from pathlib import Path
if not __debug__:
    raise RuntimeError('Enable assertions')
# T12 floor, n=41..66. active_contacts/round5/Single.py.
F12=(91,97,104,112,120,128,136,146,157,167,178,190,201,213,225,237,
     250,261,275,289,303,319,334,350,365,381)
types=[(d,p) for d in range(6,14) for p in range(1+(d if d<=9 else 17-d))]

@lru_cache(None)
def populations(n,c):
    if not n:
        return [()] if not c else []
    if not 3*n+2<=c<=7*n or (n==2 and c<9) or (n==3 and c<=11):
        return []
    ans=[]
    for i in range(n+1):
        for j in range(n-i+1):
            hs=(5,)*i+(6,)*j+(7,)*(n-i-j)
            slack=c-5*i-4*j-3*(n-i-j)
            if slack<0 or slack%2 or sum(hs)-c>n*(n-1):continue
            if slack==0 and i==0 and j<3:continue
            ans.append(hs)
    return ans

def verify(S,V,J,prices):
    assert len(prices)==len(types) and J>=0
    rows=[(*t,*r) for t,r in zip(types,prices)]
    assert all(type(y)==int for y in (S,V,J))
    for d,p,l,z,b,g in rows:
        assert all(type(y)==int for y in (l,z,b,g)) and min(z,l)>=0
        if d==p:continue
        for h,k,f,y,r,_ in rows:
            if h==k:continue
            assert 28*(b+r+z*k+y*p)<=l*(56*h-2*k*(p==0))+f*(56*d-2*p*(k==0))
    Q=min(r[2] for r in rows)
    def cost(k,s):
        return (5-k-s)*max(J,max(g-l*(18-k-2*s) for _,p,l,_,_,g in rows if p))-V*k
    U=max(cost(k,0) for k in range(6))
    L=max((cost(k,s)-U+s-1)//s for k in range(5) for s in range(1,6-k))
    for k in range(6):
        for s in range(6-k):
            for t in range(6-k-s):
                assert J*t+(5-k-s-t)*max(0,max(g-l*(18-k-2*s)
                    for _,p,l,_,_,g in rows if p))<=U+V*k+L*s

    @lru_cache(None)
    def loss(h,j,tax):
        # r is bare degree, w is the bare count into A.
        # k counts all active neighbours. At most r-w spokes go to pure highs.
        return max([0]+[(r-w)*(28*(b+z*k)-l*(28*(2*r+h)-2*k*(p==0)))
                    -28*(J*w+tax*(13-r-h))
               for r in range(6,14-h) for w in range(r+1) for k in [w+j]
               for d,p,l,z,b,_ in rows if d>p])

    @lru_cache(None)
    def mixed(n,c):
        tax=Q*(39-n)
        ans=None
        for hs in populations(n,c):
            vals={0:0}
            for h in hs:
                tmp={}
                for a,v in vals.items():
                    for k in range(max(0,h-n+1),min(c-a,h)+1):
                        tmp[a+k]=max(tmp.get(a+k,0),v+loss(h,k,tax))
                vals=tmp
            if c in vals:
                x=vals[c]-28*tax*((c-sum(10-h for h in hs))//2)
                ans=x if ans is None else max(ans,x)
        return ans

    @lru_cache(None)
    def margin(e,u,c,n,X):
        P=39-n
        par=(1-u+X)%2
        total=603-e//2-u+X-n-par
        def score(d,p,l,z,b,g):
            f=2*F12[66-d-(p==0)-41]
            base=l*(f-total)+z*(28-p-p*(13-d+p))+b*(d-p)+g*p
            return 28*(base+Q*P*max(0,9-d)-S*max(0,d-9))+l*(p==0)*(504-e-c-2*u)
        return P*min(score(*r) for r in rows)+28*(S*X-28*U-(e+c)*V-u*L-Q*P*par)-mixed(n,c)
    return J,margin

vectors=json.loads(Path(__file__).with_name('Vectors.json').read_text())
tests=[verify(*v) for v in vectors]

@lru_cache(None)
def fail(e,u,c,n,X,B):
    for i,(J,margin) in enumerate(tests):
        if margin(e,u,c,n,X)+56*J*B>0:return i+1
    return 0

if __name__=='__main__':
    print(len(tests),'integer price vectors verified')
