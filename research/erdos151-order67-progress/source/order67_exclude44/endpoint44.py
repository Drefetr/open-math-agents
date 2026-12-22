"""Rooted link tests using only exact integer set operations."""
from proof import *
from caps import families,permutations
from link9 import L,links

def obstruction(k,left,right):
    # The two families would have to force a common 0 and a common 1.
    n=1<<k
    assert left and right
    if 0 in left or 0 in right:return True
    masks=[sum(1<<j for j in range(n) if i&j and (i|j)!=n-1) for i in range(n)]
    def bad(f):
        b=(1<<n)-1
        while f and b:
            b&=masks[(f&-f).bit_length()-1]
            f&=f-1
        return b
    need=min(map(int.bit_count,right))
    badsets={bad(f) for f in left if bad(f).bit_count()>=need}
    for p in permutations(range(k)):
        perm=[1<<sum(1<<p[j] for j in range(k) if i>>j&1) for i in range(n)]
        for b in badsets:
            c=sum(x for j,x in enumerate(perm) if b>>j&1)
            if any(c&f==f for f in right):return True
    return False

def allroot(A,k):
    return {f for a in A for i,h in enumerate(a) if len(h)==k for f in families(a,i,k)}

def main():
    A=L+list(links(10))
    assert max(len(h) for a in A for h in a)==6
    F=allroot(A,6)
    assert not obstruction(6,F,F)
    print('Six common neighbours excluded',len(F))
    F=allroot(L[:7],4)
    pairs=set()
    for j,a in enumerate(L):
        if len(a)!=9 or max(map(len,a))>4:continue
        forced=[i for i,h in enumerate(a) if len(h)==4 and not obstruction(4,set(families(a,i,4)),F)]
        t=sum(map(len,a))//2
        print(j,t,*forced)
        pairs.update((t,s) for s in range(len(forced),10))
    assert max(t-s for t,s in pairs)==15
    print('Max t minus s',max(t-s for t,s in pairs))
    return pairs
if __name__=='__main__':
    main()
