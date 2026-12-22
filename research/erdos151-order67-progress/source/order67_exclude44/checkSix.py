"""Audit heavy graph coverage by expanding representatives over all labellings."""
from itertools import permutations, combinations
from sixBalance import cases
V=range(6)
E=list(combinations(V,2))
cliques=[sum(1<<E.index(z) for z in combinations(S,2)) for S in combinations(V,4)]
for f in [2,4,6]:
    A=set()
    for m,T in cases(f):
        for p in permutations(V):
            if all(p[x]<f for x in T):
                A.add(sum(1<<E.index(tuple(sorted((p[i],p[j])))) for k,(i,j) in enumerate(E) if m>>k&1))
    B={m for m in range(32768) if 4*m.bit_count()<=2+7*f and all(m&c!=c for c in cliques)}
    assert A==B
    print(f,len(A))
from sixBalance import *
from checkTriangleNine import direct,projections
from triangleNine import light,forbidden
def audit_links():
    # Independent generation for light links: choose unordered subsets before permuting.
    A=defaultdict(set)
    for g in L[:7]:
        for k in range(7):
            for J in combinations(range(8),k):
                if any(len(g[x])>=4 or sum(y not in J for y in g[x])>1 for x in range(8) if x not in J):continue
                assert k>=2
                for p in permutations(J):
                    key=k,tuple(p[j] in g[p[i]] for i in range(k) for j in range(i+1,k))
                    A[key].add((sum(map(len,g))//2,tuple(len(g[x]) for x in p)))
    B=defaultdict(set)
    total=0
    forced={i:set(z) for i,t,*z in (map(int,l.split()) for l in open('tenEnds.txt'))}
    for d,cat in [(9,L[7:]),(10,links(10))]:
        for i,g in enumerate(cat):
            if any(len(h)>=6 for h in g):continue
            t=sum(map(len,g))//2
            out=forced[i] if d==10 else {x for x in range(d) if len(g[x])>=5}
            ban=[]
            for x,y in combinations(range(d),2):
                if y not in g[x] or {x,y}&out or (d==10 and t<18):continue
                total+=1
                roots=direct(g,x,y)
                assert roots==set(projections(g,x,y))
                a,c=len(g[x])-1,len(g[y])-1
                if not any(h & forbidden(r,u,a,b,c)==h for b in [1,2] for r in roots
                           for u in light(a,b) for h in light(b,c)):
                    ban.append({x,y})
            for size in range(d-5,d+1):
                for Z in combinations(sorted(set(range(d))-out),size):
                    if any(e.issubset(Z) for e in ban):continue
                    h=tuple(sorted(len(g[x]-set(Z)) for x in range(d) if x not in Z))
                    U=tuple(sorted((len(g[x]),len(g[x]-set(Z))) for x in Z))
                    B[d,h].add((t,U))
    print('Independent link check',total,flush=True)
    return A,B


def audit_prices(db):
    # Build columns directly from the marked records. Delete only one
    # unsupported class at a time, then evaluate via counters.
    import sixBalance as sb
    lights,heavy=db
    lines=0
    for line in open('sixPrices.txt'):
        f,m,*rest=line.split()
        f,m=int(f),int(m)
        T=set(map(int,rest[:f]))
        costs=Counter({tuple(map(int,a)):int(b) for a,b in (w.split('=') for w in rest[f+1:])})
        adj=[set() for _ in range(6)]
        for j,(x,y) in enumerate(E):
            if (m>>j)&1:
                adj[x].add(y)
                adj[y].add(x)
        C=[[] for _ in range(7)]
        for w in range(6):
            wgt=sum(1+(x in T) for x in adj[w])
            key=9+(w in T),tuple(sorted(len(adj[x]&adj[w]) for x in adj[w]))
            for t,U in heavy[key]:
                if w in T and not (28<=15+f//2+t-wgt<=38):continue
                C[w].append((t,Counter((w,p,q) for p,q in U)))
        for mask in range(64):
            J=[x for x in range(6) if mask>>x&1]
            key=len(J),tuple(y in adj[x] for x in J for y in J if x<y)
            for t,D in lights[key]:
                C[6].append((t,Counter((x,p,len(adj[x]&set(J))) for x,p in zip(J,D))))
        while True:
            A={z for t,u in C[6] for z in u}
            B={z for c in C[:6] for t,u in c for z in u}
            if A==B:break
            for i in range(7):
                C[i]=[(t,u) for t,u in C[i] if set(u)<=A&B]
        score=0
        for i,c in enumerate(C):
            value=max(10000*t+sum((1 if i==6 else -1)*n*costs[z] for z,n in u.items()) for t,u in c)
            score+=value*(17 if i==6 else 1)
        assert score-30000*(92+f+(6-f)//2)==int(rest[f])<0
        lines+=1
    assert lines==566
    print('Integer inequalities checked',lines)

if __name__=='__main__':
    assert __debug__
    independent=audit_links()
    assert independent==data()
    print('Both link tables agree')
    audit_prices(independent)
