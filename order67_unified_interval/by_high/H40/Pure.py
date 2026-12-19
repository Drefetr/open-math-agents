"""Private low partners and the two-unit slack exclusion. See Pure.md."""
from itertools import product,combinations_with_replacement as multi
from functools import cache
import csv
from pathlib import Path
N={j:p for m,j,*p in (map(int,r)for r in list(csv.reader(open(Path(__file__).with_name('Populations.csv'))))[1:]) if m==126}
D=range(8,13)
Z={8:17,9:13,10:8,11:5,12:2,13:0}
C={8:[21,40],9:[18,26,30],10:[24,30,33,35],11:[22,26],12:[],13:[]}
def floor(d,c,u=0,b=0):
    if d>13 or c<40-Z[d]+u:return 9999
    i=c-40+Z[d]-u
    cap=C[d][i] if i<len(C[d]) else d*min(5,14-d)
    return max(c,2*c-cap+b)
F={d:min(c+floor(d,c) for c in range(41))for d in Z}
@cache
def pay(d,P,b):
    best=9999
    for c in range(40-Z[d],41):
        w=floor(d,c,len(P),0 if d==8 else b)
        for r in range(1,len(P)+1):
            a=sum(13-p for p in P[:r])
            gain=min(a,13-d)if r==1 else min(a-1,a//2+12-d)
            w=max(w,min(floor(d+r,i)for i in range(c,min(40,c+gain)+1))-a)
        if w<=5*d:best=min(best,c+w)
    return (best-F[d])*(60//(13-d))
@cache
def loss(p,ex=False):
    k=len(p)
    h=max(0,sum(p)-27+k)
    if k not in (2,3):return 60*h
    vals=[]
    for g in product(*[([0,1,2,3,4] if ex and i!=0 else [0,2,4])for i in (range(3) if k==3 else [1])]):
        add=0
        for i,d in enumerate(p):
            clear=[]
            weak=0
            for j,v in enumerate(p):
                if i==j:continue
                q=g[3-i-j if k==3 else 0]
                if q==0 or (q==1 and j!=0):clear.append(v)
                if q==1 and j==0 or q==2 or q==3 and j!=0:weak+=1
            add+=pay(d,tuple(sorted(clear,reverse=True)),weak)
        o=min(t+max(h,2*t+sum(max(0,j-t) for j in g))for t in range(5 if k==3 else 1))
        vals.append(60*o+add)
    return min(vals)

def check():
    if not __debug__: raise RuntimeError("assertions required")
    R=378
    price=dict(zip(D,(174,234,249,279,279)))
    co={d:(13-d)*(120*d-price[d])-60*F[d] for d in D}
    def gap(p,ex=False):
        return R+loss(p,ex)-sum(price[d] for d in p)
    assert min(gap(P) for k in range(5) for P in multi(D,k))==0
    assert min(gap((i,)+p,True) for i in range(9,13)
               for k in (1,2) for p in multi(D,k))==-9
    for k in range(5,14):
        assert R-27*60+k*min((d+1)*60-price[d] for d in D)>=0
    slack=min(120*d-price[d] for d in D)
    charge=2*min(co[d]-co[d+1] for d in range(8,12))-8*9
    bounds={j:40*R+sum(x*co[d]for d,x in zip(D,n))for j,n in N.items()}
    assert len(bounds)==49 and max(bounds.values())==1554
    assert 1554<min(2*slack,charge)
    print("Pure case: budget, unit slack, one bare",max(bounds.values()),slack,charge)
    return bounds
if __name__=='__main__':check()
