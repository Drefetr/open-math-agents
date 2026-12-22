"""Integer verification of prices.csv. No LP, catalogue or numerical arithmetic."""
import csv
from collections import namedtuple
from itertools import combinations_with_replacement, product
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit('Enable assertions')
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from coverage import floor

Cut=namedtuple('Cut','a U V p8 p9 p10 p11 p12 R N g penalty C t L lam')
def read():
    with (HERE/'prices.csv').open() as f:
        rows=csv.reader(f)
        next(rows)
        return [Cut(*map(int,r)) for r in rows]

def slack(r,d):
    return d*(r.U+r.V)-r[d-5]

def premium(r,d):
    return r.C-r.t*(d-8)+floor(r.a,d,r.U,r.V)-(13-d)*slack(r,d)

def check(r):
    a,U,V=r.a,r.U,r.V
    assert a in (24,25) and min(U,V,*r[8:])>=0
    assert floor(a,13,1,0)>65
    for d in range(8,13):
        assert slack(r,d)>=r.g and premium(r,d)>=0
    x={d:floor(a,d,U,V) for d in range(8,14)}
    # 60 units clear all fifths and denominators 13-d.
    def bill(i,j,h,dirty):
        if h>=2 or (h and dirty and j>=9):
            return 0
        return 60//(13-i)*max(0,x[i+1]-x[i]-(U+V)*(13-j))
    for k in range(14):
        for ds in combinations_with_replacement(range(8,13),k):
            D=sum(ds)
            raw=sum(r[d-5] for d in ds)-r.R+r.N*(k>=3)+r.L*(k>=4)
            for j in range(k+1):
                target=60*(raw+r.g*j+r.lam*(j-3*(j>0)))
                if target<=0:continue
                B=sum(ds[:j])
                cap=a-(k if j<2 else k-j)
                eta=max(0,D-cap)
                generic=60*V*eta+24*V*max(0,B-2*eta)+60*U*max(0,D-2*cap)
                if target<=generic:continue
                assert k in (2,3) and j<=1,(r,ds,j,generic,target)
                # Check all actual intersections, truncating only when the
                # union deficit alone already pays the target.
                for dirty in (False,True):
                    goal=target-60*dirty*r.penalty
                    if goal<=generic:continue
                    if k==2:
                        i,l=ds
                        for h in range(eta,min(i,l)+1):
                            cost=60*V*h+24*V*max(0,B-h)
                            cost+=bill(i,l,h,dirty)+bill(l,i,h,dirty)
                            assert cost>=goal,(r,ds,j,dirty,h,cost,goal)
                    else:
                        # h[i] counts the intersection of the other two.
                        lim=min(12,(goal-1)//(60*V))
                        for h in product(range(lim+1),repeat=3):
                            if sum(h)-min(h)>lim:continue
                            charge=sum(max(bill(ds[i],ds[l],h[3-i-l],dirty)
                                           for l in range(3) if l!=i) for i in range(3))
                            for t in range(min(h)+1):
                                loss=sum(h)-t
                                if loss<eta:continue
                                singles=[ds[i]+t-sum(h)+h[i] for i in range(3)]
                                if min(singles)<0:continue
                                cost=60*(V*loss+U*t)+24*V*j*min(singles)+charge
                                assert cost>=goal,(r,ds,j,dirty,h,t,cost,goal)

if __name__=='__main__':
    for i,r in enumerate(read(),1):
        check(r)
        print(i,r.a,'slack',min(slack(r,d) for d in range(8,13)),
              'premiums',*(premium(r,d) for d in range(8,13)))
    r=next(r for r in read() if r.t==607)
    assert (25*r.C+42*r.R,8*r.penalty,30*r.t)==(17807,200,18210)
    print('Verified the two-bare gap',30*r.t-25*r.C-42*r.R-16*r.penalty)
