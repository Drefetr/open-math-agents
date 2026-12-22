"""Simultaneous necessary conditions for the degree and link profiles."""
from collections import defaultdict
from peelDomain import totals as sideTotals
from functools import lru_cache
from csv import reader,writer
from itertools import combinations
from proof import *
from link9 import L

def lightBound():
    best={}
    for a in L[:7]:
        t=sum(map(len,a))//2
        for n in range(9):
            for H in combinations(range(8),n):
                if all(len(a[i])<=3 and len(a[i]&set(H))<=1 for i in H):
                    best[n]=max(best.get(n,0),t)
                    J=set(range(8))-set(H)
                    q=sum(len(a[i]&J) for i in J)//2
                    D=sum(len(a[i]) for i in J)
                    assert D<=6+len(J)+2*q and D<=3*len(J)+2
                    assert t<=8+len(J)
    return best
light=lightBound()
def allowed9():
    for line in list(open('endpoint44.txt'))[1:-1]:
        _,t,*force=map(int,line.split())
        for s in range(len(force),10):yield s,t
nine=set(allowed9())
@lru_cache(None)
def totals(steps,n):
    # For each aggregate pair store the largest possible number of link edges.
    if n==0:return {(0,0):0}
    out={}
    for (p,q),r in totals(steps,n-1).items():
        for i,j,t in steps:
            key=(p+i,q+j)
            out[key]=max(out.get(key,-1),r+t)
    return out
def other(a,b,f):
    # For eights count (to tens, to nines). For nines count (to tens, to eights).
    A=tuple((i,j,light[8-i-j]) for i in range(min(f,8)+1) for j in range(min(8-i,b)+1)
            if 2*i+j<=12 and 8-i-j in light and 8-i-j<a)
    N=tuple((i,j,16) for i in range(min(f,9)+1) for j in range(min(9-i,a)+1)
            if 9-i-j<b and 2*i+9-i-j<=11)
    Z=defaultdict(list)
    for (u,x),t in totals(A,a).items():
        if (a*8-u-x)%2 or (a*8-u-x)//2>diamond(a):continue
        Z[x].append((u,t))
    best={}
    for (v,x),t in totals(N,b).items():
        if (b*9-v-x)%2 or (b*9-v-x)//2>b*b//3:continue
        for u,s in Z[x]:
            z=10*f-u-v
            if z<0 or z%2 or z//2>f*f//3:continue
            # Sum of codegrees over edges within the heavier class.
            h=(9*b-v-x+z)//2+v
            K=4*h+v+z//2
            c=x+u
            cap=min(6*a+c+4*K,3*c+2*a+2*K)//2
            if s+min(cap,16*b+20*f)<3*(92+b//2+f):continue
            best[v,z]=max(best.get((v,z),-1),s+min(t,cap))
    return best
def diamond(n):
    if n<3:return n*(n-1)//2
    return max(n*n//4,n+diamond(n-3))

def split(rows,order):
    a,b,f,B=rows[0][1:5]
    best=other(a,b,f)
    keep=[]
    for row in rows:
        j,k,s,t,e=row[5:]
        steps={}
        for v in rows:
            if order(v)<order(row):continue
            x,y,_,z,_=v[5:]
            steps[x,y]=max(steps.get((x,y),0),z)
        # k other tens see the pivot, the remaining f-1-k miss it.
        adj=tuple(sorted((x,y,z) for (x,y),z in steps.items() if y>=1))
        non=tuple(sorted((x,y,z) for (x,y),z in steps.items() if y<=f-2))
        P=totals(adj,k);Q=totals(non,f-1-k)
        if any(t+r+u+best.get((j+i+h,k+l+m),-1000)>=3*(92+B//2)
               for (i,l),r in P.items() for (h,m),u in Q.items()):
            keep.append(row)
    totals.cache_clear()
    return keep
def sideBudget(row,choice):
    # Every ten is subject to the same extremal choice.
    D,a,b,f,B,j,k,s,t,e=row
    cap=min(11,s if choice=='heavy10' else 32+B//2-e)
    S=(10-j-k,j,k)
    R=(a-S[0],b-j,f-1-k)
    cs=12*S[0]+11*S[1]+cap*S[2]
    cr=12*R[0]+11*R[1]+cap*R[2]
    lower=8*j+18*k-cr
    upper=cs-20-9*R[1]-20*R[2]
    if lower>upper:return False
    return any(lower<=x-z<=upper for x,_ in sideTotals(S,'S')[2*t] for z,_ in sideTotals(R,'R')[2*e])

def solve():
    R=reader(open('censusDomain.csv'))
    header=next(R)
    groups=defaultdict(list)
    for line in R:
        row=tuple(map(int,line))
        if row[0]==9 or 28<=row[-1]<=38:groups[row[1:4]].append(row)
    out=writer(sys.stdout,lineterminator='\n')
    out.writerow(['choice']+header)
    for key,rows in groups.items():
        a,b,f=key
        if f==0:
            for row in rows:
                s,t=row[7:9]
                # All other nines have t'-s' at most t-s.
                steps=tuple((j,0,max(z for j0,z in nine if j0==j and z-j<=t-s))
                      for j in range(max(0,9-a),min(9,b-1)+1) if any(j0==j and z-j<=t-s for j0,z in nine))
                P=totals(tuple(v for v in steps if v[0]>=1),s)
                Q=totals(tuple(v for v in steps if v[0]<=b-2),b-1-s)
                A=totals(tuple((8-n,0,z) for n,z in light.items() if n<a and 8-n<=b),a)
                for (i,_),r in P.items():
                    for (j,_),u in Q.items():
                        y=s+i+j;x=9*b-y
                        if y%2 or y//2>b*b//3 or (8*a-x)//2>diamond(a):continue
                        if A.get((x,0),-1000)+t+r+u>=3*(92+b//2):break
                    else:continue
                    out.writerow(['max9',*row]);break
            totals.cache_clear()
            continue
        while rows:
            n=split(rows,lambda r:0)
            if n==rows:break
            rows=n
        for row in rows:out.writerow(['any10',*row])
        if rows:
            for row in split(rows,lambda r:(r[-1],-r[7])):
                if sideBudget(row,'min10'):out.writerow(['min10',*row])
            for row in split(rows,lambda r:(-r[7],r[-1])):
                if sideBudget(row,'heavy10'):out.writerow(['heavy10',*row])
if __name__=='__main__':solve()
