"""Transfer the required residual-degree-seven ten to the pivot table."""
import csv,sys
from collections import Counter,defaultdict
from itertools import product
with open('domain36.csv') as src:
    rows=csv.reader(src)
    header=next(rows)
    rows=[(name,*map(int,r)) for name,*r in rows]
other=defaultdict(set)
for name,D,a,b,f,B,j,k,s,t,e in rows:
    if name=='any10':other[a,b,f].add((j,k,s,t,e))

def parts(X,n):
    for j,k in product(range(X[1]+1),range(X[2]+1)):
        if 0<=n-j-k<=X[0]:yield n-j-k,j,k

def witnesses(row):
    name,D,a,b,f,B,j,k,s,t,e=row
    S=10-j-k,j,k
    R=a-S[0],b-j,f-1-k
    if R[2]<1:return
    for Y in parts((R[0],R[1],R[2]-1),4):
        for C in parts(S,3):
            jx=R[1]-Y[1]+C[1]
            kx=R[2]-1-Y[2]+C[2]
            sx=jx+2*kx
            assert sx==s+44-2*t-Y[1]-2*Y[2]+C[1]+2*C[2]
            if sx>s:continue
            for tx in range(10,21):
                ex=12+B//2+tx-sx
                if sx==s and ex<e:continue
                if (jx,kx,sx,tx,ex) in other[a,b,f]:
                    yield (*C,*Y,jx,kx,sx,tx,ex)

if __name__=='__main__':
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow(header)
    kept=Counter();removed=Counter();basic=Counter()
    for row in rows:
        name,D,a,b,f,B,j,k,s,t,e=row
        if name=='heavy10' and e==36:
            z=f-1-k
            q=min(z-1,4)
            if z==0 or 2*q+min(4-q,b-j)<44-2*t:basic[t]+=1
            if not any(witnesses(row)):
                removed[t]+=1
                continue
            kept[t]+=1
        out.writerow(row)
    print('weight test',sorted(basic.items()),'removed',sorted(removed.items()),'kept',sorted(kept.items()),file=sys.stderr)
