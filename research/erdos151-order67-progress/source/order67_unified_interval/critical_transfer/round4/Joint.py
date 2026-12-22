"""Optional labelled search. No exclusions in Verify.py depend on this file."""
from itertools import combinations
from pathlib import Path
import csv
import sys
from pysat.card import IDPool, CardEnc, EncType
from pysat.solvers import Solver

V = range(25)
edges = list(combinations(V,2))
triples = list(combinations(V,3))
eid = {e:i+1 for i,e in enumerate(edges)}
tid = {t:i+301 for i,t in enumerate(triples)}
loops = [(tid[t],*(eid[e] for e in combinations(t,2))) for t in triples]


def edge(u,v):
    return eid[min(u,v),max(u,v)]


def tri(u,v,w):
    return tid[tuple(sorted((u,v,w)))]


def good(graph, deleted=0):
    """Return a good colouring of this fixed subgraph if one exists."""
    with Solver(name="g4") as s:
        for t,i,j,k in loops:
            if deleted not in (i,j,k) and {i,j,k} <= graph:
                s.add_clause([i,j,k])
                s.add_clause([-i,-j,-k])
        return set(s.get_model()) if s.solve() else None


def base(s):
    # Shared variables 1..300 are the graph. 301..2600 identify triangles.
    # Each present edge e has its own colouring of Q-e on the SAME graph.
    add = s.add_clause
    pool = IDPool(start_from=2601+300*300)
    for t,i,j,k in loops:
        for a in (i,j,k):
            add([-t,a])
        add([t,-i,-j,-k])
    for i,j,k,l in combinations(V,4):
        add([-tri(i,j,k),-tri(i,j,l),-edge(k,l)])

    for deleted,(x,y) in enumerate(edges,1):
        off = 2600+(deleted-1)*300
        for t,i,j,k in loops:
            if deleted in (i,j,k):
                continue
            add([-deleted,-t,i+off,j+off,k+off])
            add([-deleted,-t,-i-off,-j-off,-k-off])
        for sign in (1,-1):
            choose=[]
            for z in V:
                if z in (x,y):
                    continue
                h=pool.id()
                choose.append(h)
                add([-h,tri(x,y,z)])
                add([-h,sign*(off+edge(x,z))])
                add([-h,sign*(off+edge(y,z))])
            add([-deleted,*choose])

    def bound(xs,n,guards=(),exact=False):
        enc = CardEnc.equals if exact else CardEnc.atmost
        clauses=enc(lits=xs,bound=n,vpool=pool,encoding=EncType.seqcounter).clauses
        for c in clauses:
            add([*guards,*c])

    # Positive variables mean the exact witness degree at the indicated vertex.
    d={(i,k):pool.id() for i in V for k in range(8,13)}
    for i in V:
        for k in range(8,13):
            bound([edge(i,j) for j in V if i!=j],k,[-d[i,k]],True)
        # One ordering inside each class makes the neighbours of 0 first.
        if 0<i<24:
            for k in range(8,13):
                add([-d[i,k],-d[i+1,k],edge(0,i),-edge(0,i+1)])
    for x,y in edges:
        ts=[tri(x,y,z) for z in V if z not in (x,y)]
        bound(ts,3,[-d[x,8],-d[y,8]])
        for i in (x,y):
            bound(ts,4,[-d[i,8]])
            bound(ts,5,[-d[i,9]])
        # No neighbourhood containment. Otherwise delete the vertex
        # with smaller neighbourhood and copy the other's colouring.
        for u,v in [(x,y),(y,x)]:
            choices=[]
            for z in V:
                if z in (x,y):
                    continue
                a=pool.id()
                add([-a,edge(u,z)])
                add([-a,-edge(v,z)])
                choices.append(a)
            add([edge(x,y),*choices])
    for x,y,z in triples:
        add([-tri(x,y,z),-d[x,8],-d[y,8],-d[z,8]])

    # Guard bounds by light count and edge count to reuse the instance.
    by_n={}
    for n in range(5,13):
        tag=pool.id()
        by_n[n]=tag
        for x in V:
            xs=[edge(x,y) for y in range(n) if y!=x]
            bound(xs,3 if x<n else 4,[-tag,-d[x,8 if x<n else 9]])
    by_m={}
    for m in (109,110):
        tag=pool.id()
        by_m[m]=tag
        # At least m+1 triangles, using the complement of the sparse variables.
        enc=CardEnc.atleast(lits=list(tid.values()),bound=m+1,vpool=pool,encoding=EncType.seqcounter)
        for c in enc.clauses:
            add([-tag,*c])
    return d,by_n,by_m

def run(limit):
    with Solver(name="g4") as s:
        d,by_n,by_m=base(s)
        print("M,E_Q,d8,d9,d10,d11,d12,outcome",flush=True)
        with Path(__file__).with_name("Survivors.csv").open() as src:
            for row in list(csv.reader(src))[1:]:
                m,e,*pop=map(int,row)
                degrees=[k for k,n in enumerate(pop,8) for _ in range(n)]
                assumptions=[d[i,k] for i,k in enumerate(degrees)]+[by_n[pop[0]],by_m[m]]
                s.conf_budget(limit)
                result=s.solve_limited(assumptions=assumptions)
                if result is None:
                    status="unknown"
                elif result is False:
                    status="infeasible-unverified"
                else:
                    model=set(s.get_model())
                    G=set(range(1,301)) & model
                    assert len(G)==m and len(model & set(tid.values()))>=m+1
                    assert all(sum(edge(i,j) in G for i in V if i!=j)==degrees[i] for i in V)
                    if good(G) is None:
                        assert all(good(G,x) is not None for x in G)
                        status="critical-"+".".join(map(str,sorted(G)))
                    else:
                        status="colourable-"+".".join(map(str,sorted(G)))
                print(*row,status,sep=",",flush=True)


if __name__=="__main__":
    run(int(sys.argv[1]) if len(sys.argv)>1 else 1000)
