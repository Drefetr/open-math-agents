"""Exact filter on the v3 induced 110-edge fibre. See README.md."""
from pathlib import Path
import sys, subprocess, tempfile, csv, gzip, hashlib
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement
if not __debug__: raise RuntimeError("Assertions required")
root=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(root/'critical_transfer/round3'))
import Bare, Cap
types=[(d,b) for d in range(8,13) for b in range(min(5,d-8)+1)]
def price(d,b):
    return {8:30,9:60,10:60,11:45,12:-200}[d]-Fraction(51*b,13-d)
for d,b in types:
    for u in range(14-d):
        assert ((13-d-u)*(60*d-price(d,b))+660*(d-8)-51*b+450*u
                <=690+30*Cap.floor(d))
    assert 30*d-price(d,b)>=210
# Bare.exact omits Venn losses of seven or more units. These cannot be near-tight.
assert 7*30+60-3*60-78>6
for k in range(4):
    least=10000
    for row in combinations_with_replacement(types,k):
        if sum(b for d,b in row)>5:
            continue
        ds=[d for d,b in row]
        cost=0
        if k>=2:
            h=max(0,sum(ds)-25+k-2)
            cost=30*h+12*max(0,sum(ds[:2])-2*h)
            if k==3:
                h=max(0,sum(ds)-25)
                cost=min(cost,30*h+12*max(0,sum(ds)-2*h))
            if any(b for d,b in row):
                # Undo the old endpoint price and its constant.
                cost=min(cost,min(Bare.exact(row),default=999)-55+
                         sum(Cap.PRICE[d] for d in ds))
            else:
                cost=min(cost,min(Cap.independent(ds)))
        least=min(least,cost+60-sum(price(*x) for x in row))
    print('k, minimum',k,least)
    assert least>=[60,0,0,78][k]
for k in range(4,14):
    assert 210*k-690>=78+72*(k-3)
assert 25*690+42*60==19770
def profiles():
    result={}
    with tempfile.TemporaryDirectory() as tmp:
        binary=Path(tmp)/'weights'
        subprocess.run(['g++','-O3','-std=c++17',str(Path(__file__).with_name('Weights110.cpp')),'-o',binary],check=True)
        for B in [2,3]:
            K=105-2*B
            lines=subprocess.check_output([binary,str(B),str(K)],text=True).splitlines()
            result[B]=[tuple(map(int,line.split()[1:])) for line in lines]
            assert result[B] and all(H<=K and L+K-H<=6 for H,a,b,d,n,L in result[B])
            print('B, profiles, maximum excess over three',B,len(lines),max(L+K-H for H,a,b,d,n,L in result[B]))
    return result

tables=profiles()
from functools import cache
from itertools import product
@cache
def cost(k,j):
    # choose numbers of degree eight marked and bare
    w=10**5
    for a,b in product(range(j+1),range(k-j+1)):
        D=9*k-a-b
        L=9*j-a
        U=25-k+(j if j>=2 else 0)
        h=max(0,D-U)
        w=min(w,30*h+30*max(0,D-2*U)+12*max(0,L-2*h)+60-60*k+30*(a+b))
    return max(w,[60,0,0,78][min(k,3)])
@cache
def mixed(rates,m5,m6,m7):
    s,t=rates
    m=m5+m6+m7
    A={0:0}
    for deg in [5]*m5+[6]*m6+[7]*m7:
        C={}
        for j in range(max(0,deg-m+1),deg+1):
            z=min(cost(k,j)-s*(k-2)-t*(k>=3) for k in range(j,j+14-deg))
            for i,v in A.items():C[i+j]=min(C.get(i+j,10**6),v+z)
        A=C
    return A
def test(v):
    B,e,u=v['aa'],v['e'],v['u']
    K=125-e-2*B-u
    c=v['D']-e-u
    cap=19770+102*B-660*(e+2*B)-450*u
    for s,t in [(0,78),(78,0),(36,42),(0,0),(60,18),(72,6)]:
        assert min(cost(k,0)-s*(k-2)-t*(k>=3) for k in range(14))>=0
        bound=s*(K-84)+t*(15 if B<=3 else 0)+mixed((s,t),v['m5'],v['m6'],v['m7']).get(c,10**6)
        if bound>cap:return False
    return True
@cache
def extras(m5,m6,m7):
    m=m5+m6+m7
    A={(0,0,0):0}
    for deg in [5]*m5+[6]*m6+[7]*m7:
        C={}
        for j in range(max(0,deg-m+1),deg+1):
            for k in range(j,14-deg+j):
                z=cost(k,j)-(cost(k,0) if k<=4 else 270+240*(k-4))
                for (i,l,r),v in A.items():
                    key=i+j,l+(k>=4),r+max(0,k-4)
                    if key[1]+key[2]>6:continue
                    C[key]=min(C.get(key,10**6),v+z)
        A=C
    return A
@cache
def strong(B,u,c,f,g,h):
    if B not in (2,3):return True
    K=105-2*B-u
    cap=19770+102*B-660*(20+2*B)-450*u
    charges=extras(f,g,h)
    for H,a,b,d,n,L in tables[B]:
        R=K-H
        if R<0 or not L and R: continue
        if n+L==15 and a+b>=6: continue
        if c>3*(f+g+h)+L+R:continue
        base=60*a+78*n+cost(4,0)*L+240*R
        for l in range(L+1):
            for r in range(R+1):
                if base+charges.get((c,l,r),10**6)<=cap:return True
    return False

assert all(cost(k,j)>=78*(k-2) for k in range(14) for j in range(k+1))
assert all(cost(k,0)>=270+240*(k-4) for k in range(4,14))
src=root/'integration/round3/v3/Hist42.csv.gz'
assert hashlib.sha256(src.read_bytes()).hexdigest()=='ed1c436b3649ae49edae91e0380a3103f0c35b87e6e5ab95cb329c77f44ffd1c'
with gzip.open(src,'rt') as stream:
    rows=[{k:int(v) for k,v in r.items()} for r in csv.DictReader(stream) if int(r['e'])==20]
assert all(0<=r['aa']<=5 for r in rows)
# Same prior tests as edge111/Impact.py on e=20.
def prior(v):
    B,u=v['aa'],v['u']
    m=v['m5']+v['m6']+v['m7']
    c=v['D']-20-u
    return B>3 or ((B!=2 or u<=1) and 660*(20+2*B)+450*u+1170+max(0,102*c-168*m)<=19770+102*B)

old=[v for v in rows if prior(v)]
new=[v for v in old if test(v) and strong(v['aa'],v['u'],v['D']-20-v['u'],v['m5'],v['m6'],v['m7'])]
def report(group):
    print('histograms, X pairs, states',len(group),sum(v['Xmask'].bit_count() for v in group),len(set((v['E'],v['D']) for v in group)))
    for E in (16,18,20):
        V=[v for v in group if v['E']==E]
        print('E, rows, D count, maximum D',E,len(V),len(set(v['D'] for v in V)),max(v['D'] for v in V))
    print('B counts',sorted(Counter(v['aa'] for v in group).items()))
report(old)
report(new)
assert len(old)==1258 and len(new)==588
assert all(v['aa']<5 and (v['aa']>2 or v['D']==20+v['u']) for v in new)
assert all(v['e']!=20 or v['E']!=20 or v['D']<=46 for v in new)
if len(sys.argv)>2:
    with open(sys.argv[2],'w',newline='') as out:
        writer=csv.DictWriter(out,fieldnames=list(new[0]),lineterminator='\n')
        writer.writeheader()
        writer.writerows(new)
