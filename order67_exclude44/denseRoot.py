from proof import *
from link9 import L,links,combinations
def code(a,h,u):
    return (sum(1<<(4*len(a[j]&h)) for j in a[u]&h),tuple(sorted(sum(1<<(4*len(a[j]&h)) for j in a[i]&h) for i in h)))
def build():
    center=set()
    owner=set()
    for a in L+list(links(10)):
        if max(map(len,a))>5:continue
        n=len(a)
        for v,h in enumerate(a):
            b=set(range(n))-h-{v}
            for i in b:
                owner.add((n-8,len(b),code(a,b,i)))
        for c in (2,3):
            for C in combinations(range(n),c):
                C=set(C)
                for u in C:
                    if not a[u]&C or any(a[i]&(C-{u}) for i in C-{u}):continue
                    H=set(range(n))-C
                    center.add((n-8,len(H),code(a,H|{u},u)))
    return center,owner
if __name__=='__main__':
    center,owner=build()
    for line in sys.stdin:
        e,cap,*r=map(int,line.split())
        print(*r)
        a=[{i for i in range(12) if h>>i&1} for h in r]
        for d in range(3,min(7,cap+3)+1):
            for q in combinations(range(12),d):
                M=set(q)
                if any(a[i]&a[j]&M for i in M for j in a[i]&M):continue
                m=sum(1<<i for i in M)
                owners=[k for k in range(3) if all((k,d,code(a,M,i)) in owner for i in M)]
                if not owners:continue
                for i in M:
                    H=a[i]
                    b=[(s-{i})|({i} if j in M else set()) for j,s in enumerate(a)]
                    b[i]=M-{i}
                    z=code(b,H|{i},i)
                    mask=sum(1<<k for k in range(3) if (k,len(H),z) in center)
                    if mask:print(m,i,mask,sum(1<<k for k in owners))
        print(0)
