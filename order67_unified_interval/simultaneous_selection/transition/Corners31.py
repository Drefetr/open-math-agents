"""Integer corner price certificate for order 31, excess 16."""
from collections import defaultdict
from functools import lru_cache
from itertools import permutations, product
from pathlib import Path
import json
from No14 import P

def freeze(x):
    return tuple(map(freeze,x)) if isinstance(x,list) else x

price={freeze(row[:-1]):row[-1] for row in
       json.loads(Path(__file__).with_suffix('.json').read_text())}


def markings(g,opposite):
    if any(len(N)>4 for N in g):
        return
    n=len(g)
    t=sum(map(len,g))//2
    candidates=[]
    for w in range(1<<n):
        m=set(P.bits(w))
        if n==8 and any(i not in m and (len(N)>3 or len(N-m)>1)
                        for i,N in enumerate(g)):
            continue
        C=sum(P.PRICE[len(N)][len(N&m)] for i,N in enumerate(g) if (i in m)==(n==8))
        s=488+1680*(n-8)-104*t+(C if n==8 else -C)
        if 0<=s<=200:
            candidates.append((m,s))
    for x,Y in enumerate(g):
        for y in Y:
            if x<y and any(not m&{x,y} for m,s in candidates) and P.impossible(g,x,y):
                candidates=[(m,s) for m,s in candidates if m&{x,y}]
    if not candidates:
        return
    edges,blocked=P.blocked(g)
    groups={(x,y):P.pair_blocks(g,edges,blocked,x,y) for x,y in edges}
    for m,s in candidates:
        D=set(blocked)
        while D:
            old=len(D)
            for x,y in edges:
                if not m&{x,y}:
                    P.sieve(D,*groups[x,y])
            if old==len(D):
                break
        if D and not any(i not in m and len(N)==4 and
                         not P.obstruction(4,set(P.families(g,i,4)),opposite)
                         for i,N in enumerate(g)):
            yield m,s


@lru_cache(None)
def family(i,x,y):
    g=P.L[i]
    choices=set()
    base=P.projections(g,x,y)
    for u,v in product(permutations(range(2)),permutations(range(2,4))):
        perm=[1<<sum(1<<t for j,t in enumerate(u+v) if w>>j&1) for w in range(16)]
        choices.update(sum(perm[w] for w in P.bits(m)) for m in base)
    return tuple(sorted(P.minimal(choices)))


def corner(i,m,x,y):
    g=P.L[i]
    a,b,c=len(g)-8,int(x in m),int(y in m)
    left=b,(len(g[x]),len(g[x]&m))
    right=c,(len(g[y]),len(g[y]&m))
    F=H=()
    if a+b+c<=1 and len(g[x])==len(g[y])==3:
        F,H=family(i,x,y),family(i,y,x)
        assert F and H
    return a,*min((left,right,F,H),(right,left,H,F))


@lru_cache(None)
def incompatible(F,H,W):
    assert F and H and W
    for f in F:
        for h in H:
            z=P.forbidden(f,h,2,2,2)
            if z and any(w&z==w for w in W):
                return False
    return True


def main():
    P.L=P.links()
    assert [len(g) for g in P.L[:68]]==[8]*7+[9]*61
    opp5=P.allroot(P.L[7:68],5)
    assert not P.obstruction(5,opp5,opp5)
    opp=P.allroot(P.L[:7],4)
    roles=defaultdict(set)
    count=0
    for i,g in enumerate(P.L[:68]):
        for m,s in markings(g,opp):
            count+=1
            total=-30240 if len(g)==8 else 89856
            for x,Y in enumerate(g):
                for y in Y:
                    if y<=x:
                        continue
                    key=corner(i,m,x,y)
                    cost=price.get(key,0)
                    total+=cost
                    a,(b,p),(c,q),F,H=key
                    roles[a,b,c,p,q].add((cost,F))
                    roles[a,c,b,q,p].add((cost,H))
            assert total<=4896*s
    tests=0
    for (a,b,c,p,q),U in roles.items():
        if not a>=b>=c:
            continue
        for z in ((d,j) for d in range(2,5) for j in range(d+1)):
            V=roles.get((b,a,c,p,z),())
            W=roles.get((c,b,a,z,q),())
            for (u,F),(v,H),(w,J) in product(U,V,W):
                if u+v+w<0:
                    tests+=1
                    assert incompatible(F,H,J)
    assert -30240*15+89856*16==4896*201
    print(count,'markings,',tests,'negative corner triples all incompatible')
    print('Slack >= 201, hence exactly 133 triangles at order 31 and excess 16')


if __name__=='__main__':
    main()
