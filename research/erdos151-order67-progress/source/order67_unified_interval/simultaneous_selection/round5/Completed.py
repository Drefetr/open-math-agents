"""Completed signed-host X masks. See Completed.md."""
from bisect import bisect_left
from functools import cache
from itertools import product
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

HERE=Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Enable assertions")


def _load(path):
    spec=spec_from_file_location(path.stem,path)
    obj=module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj


R=_load(HERE/'Residual.py')
Z=_load(HERE.parent/'round3/Zero.py')
S=R.S
PRICES=tuple((0,y) for y in (76,84,88,92,96,100,104,110,116,124,130,136,142,148,154,160,168))+tuple(
    (175,y) for y in range(105,211,7))


@cache
def _penalty(a,p,j):
    def sq(x,y):
        return (x+y//2)**2+(x+(y+1)//2)**2
    return (a-p-j)*sq(p,j)+p*sq(p-1,j)+j*sq(p,j-1)


@cache
def _extra(a,e,c,D,z,rate):
    if not rate:
        return S*R.active(a,e,c,D,z)
    return max(B*a+Q*e+H*c+U*(D-e-c)+P*2*z for B,Q,H,U,P in R._prices(a,rate))


def zero_cap(a,z):
    if a>=30 and z<=a-30:
        return 5
    if a>=27 or z<=a-24:
        return 8
    return 13


@cache
def _constant(a,e,b,p):
    value=Z.pure(a,0,0,b,p)
    if not p:
        return value
    # In a completed graph we can use the stronger reverse floor in (1).
    n,k=66-b,a-p
    rev=max(0,2*k-Z.budget(a,b,p))
    A=18*k-e-8*p-2*rev
    F=Z.F12[n-41]
    cost=max((2*k*l+2*(n-k)*r-(u-v)*A-4*v*F+2*v-1)//(2*v)
             for u,l in R.lines(n) for v,r in R.lines(n) if u>=v)
    return value-max(R.pure(a,e,b,p),2*a*cost)


@cache
def _pure(a,e,rate,price,zeros):
    """For each population size and parity, return thresholds and bit masks."""
    hit,loose={},{}
    for b in range(6,14):
        key=max(0,b-9),(13-b)%2
        top=max(S*(_constant(a,e,b,p)+price*p)-2*rate*_penalty(a,p,0) for p in range(1,Z.CAP.get(b,b)+1))
        hit[key]=max(hit.get(key,top),top)
        loose[key]=max(hit[key],loose.get(key,top),S*_constant(a,e,b,0))
    table={(0,0):0}
    ans={}
    for j in range(1,68-a):
        nxt={}
        for (x,q),v in table.items():
            for (y,s),w in (loose if j<=zeros else hit).items():
                key=x+y,q^s
                if key not in nxt or v+w>nxt[key]:
                    nxt[key]=v+w
        table=nxt
        if j>=65-a:
            for bit in (0,1):
                pairs=sorted((v,x) for (x,q),v in table.items() if q==bit)
                values=[v for v,x in pairs]
                masks=[0]*(len(values)+1)
                for i in range(len(pairs)-1,-1,-1):
                    masks[i]=masks[i+1]|(1<<pairs[i][1])
                ans[j,bit]=values,masks
    return ans


@cache
def _mixed(a,c,n,r,t):
    if n==0:
        assert c==0
        hs=()
    elif n==1:
        assert 5<=c<=9
        hs=(c,)
    else:
        assert n==2 and c==9
        hs=(5,6)
    profiles=set()
    for bare in product(*(range(max(0,6-h),14-h) for h in hs)):
        if sum(b<6 for b in bare)!=r or sum(max(0,5-b) for b in bare)!=t:
            continue
        odd=sum(13-b-h for b,h in zip(bare,hs))%2
        costs=tuple(sum(max(S*(Z.exact(a,2*b+h,p,h-int(n==2))+price*p)-2*rate*_penalty(a,p,h-int(n==2))
                            for p in range(b+1)) for b,h in zip(bare,hs))
                    for rate,price in PRICES)
        profiles.add((odd,costs))
    return tuple(sorted(profiles))


@cache
def completed(a,e,c,D,z,n,r,t):
    """Returns a Python int. Bit X set means this necessary test passes."""
    u=D-e-c
    assert 26<=a<=31 and e in (16,18,20) and u>=0 and 0<=r<=n<=2
    if z<0 or 2*z>5*a-D:
        return 0
    P=67-a-n
    L=2*u+e+c
    zeros=zero_cap(a,z)
    base=(-(a-1)*(84*a+58*L)-58*(8*a+e)+8*(2*u+c)-232*z
          -2*L*(P-zeros))
    out=0
    for odd,costs in _mixed(a,c,n,r,t):
        mask=-1
        for (rate,price),cost in zip(PRICES,costs):
            values,masks=_pure(a,e,rate,price,zeros)[P,1^(u%2)^odd]
            cut=S*(price*(5*a-D-2*z)-base)+_extra(a,e,c,D,z,rate)-cost
            mask &= masks[bisect_left(values,cut)]
            if not mask:
                break
        out|=mask
    return out
