"""Check the two-rank criterion and the actual seven new sites on small exteriors."""
from itertools import combinations, product
from pathlib import Path
import sys

base = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(base))
from glue import alpha, graph, simple_tf, vertices, edge
from Folding.critical import augment, independent, profile


def subsets(s):
    u = s
    while True:
        yield u
        if not u:
            return
        u = (u-1)&s


def attach(g,*rows):
    h = list(g)+[0]*len(rows)
    for i,row in enumerate(rows,len(g)):
        for j in vertices(row):
            edge(h,i,j)
    return h


def test(g,left,right,Y,Z,adjacent,b):
    n = len(g)
    core = attach(g,left,right)
    if adjacent:
        edge(core,n,n+1)
    assert simple_tf(core) and alpha(core)==b
    U,V = Y | 1<<(n+1), Z | 1<<n
    assert independent(core,U) and independent(core,V)
    assert all(s&U and s&V for s in profile(core)[1] if s.bit_count()==b)
    h = augment(attach(core,V),n+2,n+1,U)
    assert len(h)==n+7 and simple_tf(h) and alpha(h)<=b+1


def checks(n):
    edges = list(combinations(range(n),2))
    full = (1<<n)-1
    graphs = inputs = first = second = overlap = conflict = proper = 0
    for s in range(1<<len(edges)):
        g = graph(n,[edges[i] for i in vertices(s)])
        if not simple_tf(g):
            continue
        rank,sets=profile(g)
        b=rank[-1]
        if b<3:
            continue
        graphs+=1
        done=set()
        top=[m for m in sets if m.bit_count()==b]
        near=[m for m in sets if m.bit_count()==b-1]
        rows=[r for r in sets if all(r&m for m in top)]
        eligible={y:top+[i for i in near if not i&y] for y in rows}
        good={(r,y):[u for u in subsets(r) if all(i&u for i in eligible[y])]
              for r,y in product(rows,repeat=2)}
        pairs=[(r,y) for r,y in good if good[r,y]]
        for (A,Y),(C,Z) in product(pairs,repeat=2):
            if A&Z or C&Y:
                continue
            inputs+=1
            if rank[full & ~(A|C)] <= b-2:
                first+=1
                if "first" not in done:
                    test(g,A,C,Y,Z,False,b)
                    done.add("first")
            K=A&C
            da=[i&K for i in eligible[Y] if not i&A&~K]
            dc=[i&K for i in eligible[Z] if not i&C&~K]
            assert all(da+dc)
            xs=[x for x in subsets(K)
                if all(x&d for d in da) and all(d&~x for d in dc)]
            brute=any(not l&r for l,r in product(good[A,Y],good[C,Z]))
            assert brute==bool(xs)
            if not xs:
                conflict+=1
                continue
            second+=1
            overlap+=bool(K)
            proper+=0 not in xs and K not in xs
            category=(bool(K),0 not in xs and K not in xs)
            if category not in done:
                for x in xs:
                    test(g,(A&~K)|x,C&~x,Y,Z,True,b)
                done.add(category)
    print('Order, exteriors, tuples, first, split, split with overlap, proper only, conflict:',
          n,graphs,inputs,first,second,overlap,proper,conflict)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    for n in range(3,6):
        checks(n)
