"""Common population. Integer rows are lower bounds or equalities."""
import csv, sys
from pathlib import Path
from functools import lru_cache
from collections import defaultdict
HERE=Path(__file__).resolve().parent
PARENT=HERE.parent
sys.path.insert(0,str(PARENT/'active_contacts'))
from contacts import system, boundary, PRICES
from deletion_rows import delete_count, exact
from model import penalty
from Harvest import caps
from itertools import combinations_with_replacement

def data(source):
    with open(source) as f:
        for line in csv.DictReader(f):
            yield {k:int(v) for k,v in line.items()}

def first(mask):
    return (mask&-mask).bit_length()-1

@lru_cache(None)
def coverage(a):
    path=PARENT/'inactive_recurrence'/'coverage.csv'
    return [v for v in data(path) if v['a']==a]

def threshold(a,d,U,V):
    z=(17,13,8,5,2,0)[d-8]
    cap=((21,27),(18,26,30),(24,30,33,35),(22,26),(),())[d-8]
    return min(U*max(q,2*q-(cap[i] if i<len(cap) else d*min(5,14-d)))+V*q
               for i in range(z+1) for q in [67-a-z+i])

@lru_cache(None)
def payment(a,j,p,q):
    v=coverage(a)[j]
    U,V=v['U'],v['V']
    def cost(ds):
        D=sum(ds)
        eta=max(0,D-a+p)
        B=sum(ds[:q])
        def loss(s):
            return 60*V*s+24*V*max(0,B-2*s)+60*U*max(0,D-2*(a-p))
        c=loss(eta)
        if p+q==2 and q<2 and eta==0:
            x,y=ds
            pay=sum((60//(13-i))*max(0,threshold(a,i+1,U,V)-threshold(a,i,U,V)-(U+V)*(13-k))
                    for i,k in [(x,y),(y,x)])
            c=min(loss(1),c+pay)
        return c-60*sum(v['p'+str(i)] for i in ds)
    # With many contacts the independent pointwise minima are cheaper to evaluate.
    if p+q>=6:
        return 60*((p+q)*min(V*i-v['p'+str(i)] for i in range(8,13))-V*(a-p)+U*max(0,8*(p+q)-2*(a-p)))
    return min(map(cost,combinations_with_replacement(range(8,13),p+q)))

def attach(a,tag,r,o):
    if tag[0]!='v':return
    _,d,b,k,p,q,t=tag
    A=int(k>0)
    I=int(b<6)-A
    h=d-b
    n=(b-p) if t else 0
    w=d+b
    for j,v in enumerate(coverage(a)):
        i=p+q
        if A:
            val=(d-i)*((v['U']+v['V'])*i-v.get('p'+str(i),0))-threshold(a,i,v['U'],v['V'])
            val*=60
        else:
            val=-payment(a,j,p,q)
        r['cov'+str(j)]=val
    r['induced']=o['e']
    r['Q']=29*w-penalty(w)
    r['W']=w
    r['X']=o['X']
    r['demand']=-o['X']
    r['P']=o['P']
    r['B']=o['P11']
    r['C']=o['P12']
    r['N']=-o['P13']
    r['debt']=I*(5-b)
    r['slack']=A*(13-d)
    r['rank1']=40*(h-q)*(h>=8)-{0:0,5:160+8*q,6:128+5*q,7:32}.get(h,0)
    r['rank2']=10*A*(h-q) if A else (-40,-32,-8,24,72,100,110,120,130)[h-5]-20*q*(h>=10) if I else -{5:40+2*q,6:32+q,7:8}.get(h,0)
    if a==24:r['ambient']=-A*(p+q-8)
    r['K']=int(not A)*(p+q)
    r['heavy']=A*(10*(k>=9)-2+k-8)
    for j in range(1,a-23):
        r['del'+str(j)]=exact(a,j,A,w,p,q)

def base(a):
    eq,rhs,cols=system(a,[])
    eq.remove('choose')
    del rhs['choose']
    eq.add('induced')
    if a==24:rhs['ambient']=-24
    for tag,r,o in cols:
        attach(a,tag,r,o)
    return eq,rhs,cols

def parameters(z,loss):
    a,E,D,e,H=[z[k] for k in ('a','E','D','e','H')]
    rho=6*int(7*E<6*a or a==24)
    r=dict(high=H,stateE=E,stateD=D,induced=e,boundary=boundary(a,H),
           width=29*1336-loss[a,E,D],angles=-rho,activeRaw=rho,activeAA=rho,
           tA=rho,activeT=rho,paid=rho,lift=rho,minimumLoss=6-rho,strictRow=6-rho,
           rankStrict=a*(6-rho),Q=z['Q'],W=z['W'],P=z['p'],B=z['B'],C=z['C'],
           N=-min(z['N'],z['nmask'].bit_length()-1),X=z['x'],K=z['K0'],
           debt=first(z['debt']),slack=first(z['slack']))
    if a==24:
        r.update(minTen=1,maxTen=-{20:7,22:10,24:12}[E])
    for j,(scale,_,C,K,R) in enumerate(PRICES):
        r[f'pure{j}']=scale*rho
    return r
