"""Sharper local prices for edge-minimal witnesses of excess fourteen.
Run with the directory containing TenPrice.py, TenLinks.cpp, MaxLink.cpp.
"""
from pathlib import Path
from itertools import permutations
import sys, subprocess, tempfile
assert __debug__
default = Path(__file__).resolve().parents[2]/'order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30'
sys.path.insert(0,str(Path(sys.argv[1]).resolve() if len(sys.argv)>1 else default))
import TenPrice as P
from TenPrice import *
def near(L,limit=5000):
    data=[]
    opp=allroot(L[:7],4)
    for i,g in enumerate(L[:68]):
        n=len(g)
        t=sum(map(len,g))//2
        cases=[]
        cap=488+1680*(n-8)
        for mask in range(1<<n):
            m=set(bits(mask))
            if any((len(N)>4 or n==8 and (len(N)>3 or len(N-m)>1)) and x not in m
                   for x,N in enumerate(g)):continue
            price=sum(PRICE[len(N)][len(m&N)] for j,N in enumerate(g) if (j in m)==(n==8))
            slack=cap-104*t+(price if n==8 else -price)
            if 0<=slack<=limit:
                cases.append((m,slack))
        if not cases:continue
        for x,N in enumerate(g):
            for y in N:
                if y<=x or not any(x not in m and y not in m for m,z in cases):continue
                if impossible(g,x,y):
                    cases=[(m,z) for m,z in cases if x in m or y in m]
        if not cases:continue
        edges,base=blocked(g)
        groups={(x,y):pair_blocks(g,edges,base,x,y) for x,y in edges}
        for m,z in cases:
            D=set(base)
            while D:
                old=len(D)
                for x,y in edges:
                    if not {x,y}&m:sieve(D,*groups[x,y])
                if old==len(D):break
            if D:
                if any(x not in m and len(N)==4 and not obstruction(4,set(families(g,x,4)),opp) for x,N in enumerate(g)):continue
                labels=tuple(sorted((int(x in m),len(N),len(N&m)) for x,N in enumerate(g)))
                data.append((n,i,z,labels,tuple(sorted(m))))
    return data

def slacks(r):
 n,i,z,l,*_=r
 t=sum(p for d,p,j in l)//2
 P=[(),(),(4,9,6),(0,14,14,10),(0,0,0,18,12)]
 return -76+149*(n-8)+120+15*(n-8)-10*t+(17-2*n)*sum(P[p][j] for d,p,j in l if d!=n-8)
def sums(data,k,lim):
    entries=sorted(set((z,sum(256**(p*(p+1)//2-3+j) for d,p,j in labels if 8+d!=k),
                     tuple((p,j)for d,p,j in labels if 8+d==k)) for n,i,z,labels in data if n==k))
    print(k,"signatures",len(entries))
    out=defaultdict(list)
    def rec(i,h,z,u,A,Z=()):
        if not h:
            if any(v%2 for v in A.values()):return
            if sum((j if k==9 else p-j)*v for (p,j),v in A.items())%6:return
            out[z,u].append(Z)
            return
        for j in range(i,len(entries)):
            delta,v,B=entries[j]
            if z+delta>lim:break
            rec(j,h-1,z+delta,u+v,A+Counter(B),Z+(j,))
    rec(0,13+(k==9),0,0,Counter())
    print(k,"totals",len(out))
    return out,entries

def run(L,M,tmp):
    exe=tmp/'light'
    subprocess.run(['g++','-O3','-std=c++17',str(Path(__file__).with_suffix('.cpp')),'-o',str(exe)],check=True)
    with (tmp/'marks23.txt').open('w') as f:
        for n,i,z,l,m in M:print(i,n,0,len(m),sum(1<<x for x in m),file=f)
    with (tmp/'links19.txt').open('w') as f:
        for g in L[:68]:print(len(g),*[sum(1<<y for y in N) for N in g],file=f)
    killed=set()
    for i,g in enumerate(L[:7]):
        maps=[p for p in permutations(range(8)) if all(len(g[p[x]])==len(N) and all(p[y] in g[p[x]] for y in N) for x,N in enumerate(g))]
        for j,m,d in JOBS:
            if i!=j:continue
            assert d==-1 or not m>>d&1
            subprocess.run([str(exe)],cwd=tmp,input=f'{i} {m} {d} -1 0',text=True,stderr=subprocess.DEVNULL,check=True)
            killed.update((i,tuple(sorted(p[x] for x in bits(m)))) for p in maps)
    return [r for r in M if (r[1],r[4]) not in killed]

JOBS=[
(0,39,-1), (0,47,-1), (0,99,-1), (0,103,-1), (0,107,-1), (1,37,-1), (1,39,-1), (1,45,-1), (1,47,-1), (1,61,-1), (1,103,-1), (1,163,-1), (1,165,-1), (1,167,-1), (1,171,-1), (1,173,-1), (2,33,-1), (2,35,-1), (2,39,-1), (2,41,-1), (2,43,-1), (2,47,-1), (2,57,-1), (2,59,-1), (2,99,-1), (2,103,-1), (2,107,-1), (2,163,-1), (2,171,-1), (3,31,-1), (3,47,-1), (3,139,-1), (3,143,-1), (4,122,-1), (4,139,-1), (4,143,-1), (4,155,-1), (4,170,-1), (4,171,-1), (4,203,-1), (4,211,-1), (4,232,-1), (4,233,-1), (5,143,-1), (5,203,-1), (6,55,-1), (6,139,-1), (6,143,-1), (6,147,-1), (6,155,-1), (0,63,6), (0,111,4), (0,231,3), (1,63,6), (1,111,4), (1,175,4), (1,231,3), (2,63,6), (2,111,4), (2,231,3), (4,219,2), (5,175,4), (6,63,6), (6,159,6),
]
L=P.L=P.links()
M=near(L)
print('Small masks',len(M),flush=True)
assert len(M)==6591
for n,i,z,l,m in M:
    count=sum(p==4 and j<=2 and d!=n-8 for d,p,j in l)
    if n==9:assert count==0
    if n==8 and (1,4,0) in l:assert count>=2
with tempfile.TemporaryDirectory() as tmp:
    R=run(L,M,Path(tmp))
assert min(map(slacks,R))==0
data=P.tighten([(n,i,slacks((n,i,z,l)),l) for n,i,z,l,m in R if slacks((n,i,z,l))<=4],4)
A,LA=sums(data,8,4); B,LB=sums(data,9,4)
pairs=[(u,v) for (z,w),os in A.items() for u in os for v in B[4-z,w]]
print(len(pairs))
for u,v in pairs:
 labels=[P.unpack(8,LA[i]) for i in u]+[P.unpack(9,LB[i]) for i in v]
 assert not P.compatible([8]*13+[9]*14,labels)
assert len(pairs)==1
print('No maximum-nine case',flush=True)
for g in L[:7]:
    for x,N in enumerate(g):
        if len(N)>3:continue
        left=[y for y in range(8) if y!=x]
        h=[{j for j,z in enumerate(left) if z in g[y]} for y in left]
        assert not blocked(h)[1]
def test_tens():
    original,remain=Counter(),Counter()
    for g in L:
        if len(g)!=10:continue
        t=sum(map(len,g))//2
        must={i for i,N in enumerate(g) if len(N)>4}
        assert t<=20
        cases=[]
        for h in range(11):
            if 104*t+276*(10-h)<3344:continue
            for xs in combinations(range(10),h):
                m=set(xs)
                if not must<=m:continue
                z=104*t+sum(PRICE[len(N)][len(m&N)] for i,N in enumerate(g) if i not in m)
                if z>=3344:
                    original[t]+=1
                    cases.append(m)
        if not cases:continue
        for i,N in enumerate(g):
            for j in N:
                if j<=i or not any(i not in m and j not in m for m in cases):continue
                if impossible(g,i,j):
                    cases=[m for m in cases if i in m or j in m]
        if not cases:continue
        remain[t]+=len(cases)
        if t==20:
            # Every surviving marking contains a light vertex with a pair
            # of light twins as neighbours in this five-cycle blow-up.
            pairs={frozenset(N) for N in g}
            assert len(pairs)==5 and all(sum(N==p for N in g)==2 for p in pairs)
            assert all(len(N)==4 for N in g)
            assert all(any(x not in m and any(len({y for y in N if y not in m and g[y]==p})==2
                                    for p in pairs) for x,N in enumerate(g)) for m in cases)
            i,j=next((a,b) for a,b in combinations(g[0],2) if g[a]==g[b])
            cases=[set(range(10))-{0,i,j}]
        edges,base=blocked(g)
        for m in cases:
            D=set(base)
            while D:
                last=len(D)
                for x,y in edges:
                    if x in m or y in m:continue
                    sieve(D,*pair_blocks(g,edges,D,x,y))
                    if not D:break
                if len(D)==last or not D:break
            assert not D,(g,t,m,len(D))
    print(original,remain,flush=True)
test_tens()
