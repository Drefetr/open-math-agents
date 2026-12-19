"""Extra charges on a signed host. See Residual.md for the transfer proof."""
from functools import cache
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'active_contacts'))
from deletion_rows import F12

# Order67LowerOverlap.py, final propagate call. Only these T11 orders
# can occur (52 <= n <= 65, 0 <= i <= 12). Larger orders are impossible.
T11=dict(enumerate((93,100,109,119,128,139,149,159,170,180,191,203,
                    216,229,241,255,269,283,299,316),39))
S=1000
RATES=(125,150,175,200,225,250,300)

@cache
def lines(n):
    assert 52<=n<=65
    f={i:2*(i*i+T11[n-1-i])-n*i for i in range(13) if n-1-i in T11}
    slopes={v-f[i+1] for i,v in f.items() if i+1 in f and v>f[i+1]}
    return tuple((s,min(y+s*i for i,y in f.items())) for s in sorted(slopes))


@cache
def pure(a,e,b,p):
    """Subtract from Joint.profile on a pure vertex, before completion."""
    assert 26<=a<=31 and 16<=e<=20 and 0<=p<=b<=13
    if not p:
        return 0
    k=a-p
    n=66-b
    rev=0
    if b>=10:
        z=(17,8,3,0)[b-10]
        rev=max(0,2*k-min(195-14*b,k+z,(14-b)*b+2*z))
    A=18*k-e-8*p-2*rev
    F=F12[n-41]
    cost=max((2*k*l+2*(n-k)*r-(u-v)*A-4*v*F+2*v-1)//(2*v)
             for u,l in lines(n) for v,r in lines(n) if u>=v)
    return 2*a*max(0,cost)


@cache
def _one(a,d,p,rate):
    """A surviving active vertex in one comparison, scaled by S."""
    assert 0<=p<=d<=13
    n=65-d
    k=a-2-p
    F=F12[n-41]
    f=2*(d*d+F)-66*d
    charge=max((2*rate*(k*l+(n-k)*r-2*v*F))//(u-v)
               for u,l in lines(n) for v,r in lines(n) if (u-v)*S>=v*rate)
    return S*f+charge+2*rate*(p*(p+d)-(a-1)*d)


@cache
def _two(a,b,h,p,q,rate):
    return min(_one(a,b+i+j,p+i,rate)+_one(a,b+h-i-j,p+q-i,rate)
               for i in range(q+1) for j in range(h-q+1))


@cache
def _costs(a,rate):
    opts={}
    for h in range(8,14):
        for b in range(14-h):
            for q in range(8,h+1):
                for p in range(b+1):
                    val=(a-1-p-q)*_two(a,b,h,p,q,rate)
                    if p:
                        val+=p*_two(a,b-1,h,p-1,q,rate)
                    val+=q*_two(a,b,h-1,p,q-1,rate)
                    old=(a-1)*(84+58*(18-2*b-h))+116*p+58*q
                    opts[q-8,h-q,13-b-h,p]=val-S*old
    return opts


@cache
def _prices(a,rate):
    # Build lower affine supports, checking the inequality at every column.
    C=_costs(a,rate)
    slopes={C[0,0,0,p+1]-C[0,0,0,p] for p in range(5)}
    out=[]
    for P in sorted(slopes):
        B=min(v-P*p for (i,j,k,p),v in C.items() if not i+j+k)
        Q=min((v-P*p-B)//i for (i,j,k,p),v in C.items() if i and not j+k)
        H=min((v-P*p-B-Q*i)//j for (i,j,k,p),v in C.items() if j and not k)
        U=min((v-P*p-B-Q*i-H*j)//k for (i,j,k,p),v in C.items() if k)
        assert all(B+Q*i+H*j+U*k+P*p<=v for (i,j,k,p),v in C.items())
        out.append((B,Q,H,U,P))
    return tuple(out)


@cache
def active(a,e,c,d,z):
    """Extra amount to subtract once from the Joint active subtotal.
    Use actual signed d and z, before completion. Where z is a range,
    take the MINIMUM boost over its potentially realisable values.
    """
    assert 26<=a<=31 and 16<=e<=20 and d>=e+c and 0<=2*z<=5*a-d
    K=5*a-d-2*z
    M=2*a*(67-a)
    R=(a-1)*(2*K+c)
    h=R//M
    exterior=(2*h+1)*R-h*(h+1)*M
    best=max(B*a+Q*e+H*c+U*(d-e-c)+P*2*z+2*rate*exterior
             for rate in RATES for B,Q,H,U,P in _prices(a,rate))
    return max(0,(best+S-1)//S)


def check():
    sys.path.insert(0,str(ROOT.parent/'order67_lower'))
    from Order67LowerFloors import propagate
    rows=propagate({(10,37):101,(10,38):110,(10,39):119,(11,47):168,
                    (12,51):178,(12,58):261})
    assert {n:m for n,m in rows[11].items() if n>=39}==T11
    assert tuple(rows[12][n] for n in range(41,67))==F12
    for a in range(26,32):
        for rate in RATES:
            _prices(a,rate)
        for e in (16,18,20):
            for b in range(14):
                for p in range(b+1):
                    assert pure(a,e,b,p)>=0
    print('Residual profiles checked.')


if __name__=='__main__':
    check()
