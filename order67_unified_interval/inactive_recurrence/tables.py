"""Exact small profile tables. Run after projection.py. No graph search."""
from collections import defaultdict
import csv
from projection import HERE, compare
import local
from coverage import prices, floor


def cross(H,a,e):
    # B alone is also an admissible comparison exterior.
    w=floor(67-H,8,1,0)
    assert all(floor(67-H,d,1,0)-(d-8)*(13-d)>=w+d-8 for d in range(8,14))
    return (w*a+e+7)//8


def baseline(rows):
    result=[]
    for H in range(33,44):
        for r in range(46-H):
            a=67-H-r
            Dmax=5*a
            max_A=2*min(y//(2*t) for t,s,g,y in rows[a])
            feasible=[]
            for E in range(8,max_A+1,2):
                q=local.second(a,E)
                if 16*E+q>31*a+3*H or 11*E+q>6*a+18*H or 19*E+q>46*a:continue
                for A in range(E,max_A+1,2):
                    umax=min(5*a-A,min((y-t*A)//s for t,s,g,y in rows[a]))
                    if umax>=0:feasible.append((E,A,5*a-A-umax))
            lo=min(x[2] for x in feasible)
            hi=Dmax-8
            result.append((H,r,a,max(x[0] for x in feasible),max_A,lo,hi,
                           max(cross(H,a,8),lo-13*r),hi,r,6*r))
    compare('baseline.csv','H r a E_max ambient_cap K_min K_max AB_min AB_max Delta_min Delta_max',result)


def stronger(rows):
    groups=defaultdict(list)
    with (HERE/'profiles.csv').open() as f:
        data=csv.reader(f)
        next(data)
        for row in data:
            mode,H,r,a,e,D,ds,us,lo,hi=map(int,row)
            assert r==67-H-a and 24<=a<=34 and 2*e>a and D>=e and e%2==0
            assert a!=24 or 20<=e<=24
            assert 0<ds<1<<(5*r+1) and 0<us<1<<(D-e+1)
            # Verify local interval endpoints by direct tests at all bAA,
            # using a closed form for the convex minimum over E.
            # Costs 11E+9(e-E)+second increase with E.
            x=20 if a==24 else a//4*2+2
            q,w=divmod(x,a)
            value=11*x+9*(e-x)+(a-w)*q*(q-1)+w*q*(q+1)+6*(a==24)
            valid=[]
            for u in range(D-e+1):
                m=D-e-u
                if m==1 or mode and 0<m<5:continue
                for b in range((5*a-D)//2+1):
                    z=e+2*b
                    if a==24 and z>24:break
                    if any(t*z+s*u+g*m>y for t,s,g,y in rows[a]):break
                    # Disallow any donor-plane violation before paying AI.
                    lhs=2*(value+6*m+u-6*a)
                    if any(lhs>2*(H*C+v*(5*a-D-2*b))+t*m for v,t,C in local.planes(mode)):break
                    valid.append((u,5*a-z-u))
            assert sum(1<<u for u in set(v[0] for v in valid))==us
            assert min(y for _,y in valid)==lo and max(y for _,y in valid)==hi
            delta=r+ds.bit_length()-1
            groups[mode,H,r,a].append((e,D,delta,lo,hi,ds.bit_count()*us.bit_count()))
    result=[]
    for (mode,H,r,a),xs in sorted(groups.items()):
        lo=min(x[3] for x in xs)
        hi=max(x[4] for x in xs)
        d=max(x[2] for x in xs)
        result.append((mode,H,r,a,len(xs),sum(x[5] for x in xs),max(x[0] for x in xs),
                       max(x[1] for x in xs),d,max(x[1]+x[2] for x in xs),
                       max(0,6*r-d),lo,hi,max(cross(H,a,local.floor_E(a)),lo-13*r),hi))
    assert len(result)==132
    compare('summary.csv','reduced H r a pairs tuples e_max D_max Delta_max joint_max bI_min K_min K_max AB_min AB_max',result)
    for H in range(33,44):
        sub=[x for x in result if x[0]==0 and x[1]==H]
        print(H,sum(x[4] for x in sub),max(x[6] for x in sub),max(x[8] for x in sub),
              max(x[9] for x in sub),sub[-1][8],sub[-1][10],sub[-1][11:13])


if __name__=='__main__':
    rows=prices()
    baseline(rows)
    stronger(rows)
