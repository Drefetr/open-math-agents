"""Control of the degree-three trace conditions in Structural.md."""
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'Folding'))
from critical import bits,link,independent,triangle_free,profile,critical


def distance_control():
    # Two length-four branches at u, with a vertex at distance four
    # along each as the simultaneous split centres.
    g = [0]*9
    for branch in ((0,1,2,3,4),(0,5,6,7,8)):
        for x,y in zip(branch,branch[1:]):
            link(g,x,y)
    h = list(g)+[0,0]
    for i,centre in enumerate((4,8)):
        link(h,centre,0)
        for v in bits(g[centre] | g[0]):
            link(h,9+i,v)
    link(h,4,10)
    assert triangle_free(h) and profile(h)[0][-1] <= profile(g)[0][-1]
    print('Two simultaneous splits on a nine-vertex path: passed')


def claw(g,rows):
    n = len(g)
    out = list(g)+[0]*4
    for i,A in enumerate(rows):
        link(out,n+3,n+i)
        for v in bits(A):
            link(out,n+i,v)
    return out


def star_test(g,X):
    """Gain |X|+2 at the cost of one unit if the weighted rank allows it."""
    n = len(g)
    rows = [g[v] for v in bits(X)] + [X]
    h = list(g)+[0]*(len(rows)+1)
    for i,part in enumerate(rows):
        link(h,n+len(rows),n+i)
        for v in bits(part):
            link(h,n+i,v)
    assert triangle_free(h)
    return h


def example():
    g = [0]*8
    for u,v in [(0,1),(1,2),(2,3),(4,5),(6,7)]:
        link(g,u,v)
    A,B,D = rows = (17,72,160)
    r,sets = profile(g)
    assert r[-1]==4 and independent(g,A|B)
    assert not independent(g,A|D) and not independent(g,B|D)
    h = claw(g,rows)
    rh,iset = profile(h)
    assert rh[-1]==5 and critical(h,rh) and triangle_free(h)
    assert any(all(s&t for t in iset if t.bit_count()==5) for s in iset)
    traces = {(s.bit_count(),sum(1<<i for i,a in enumerate(rows) if s&a))
              for s in sets}
    assert all((3,a) in traces and (4,7^a) in traces for a in [1,2,4])
    # All five-vertex replacements with new neighbourhoods unions of whole rows.
    checked = 0
    pairs = list(combinations(range(5),2))
    for mask in range(1<<10):
        j = [0]*5
        for e in bits(mask):
            link(j,*pairs[e])
        if not triangle_free(j):
            continue
        rank,subs = profile(j)
        for x in subs:
            for y in subs:
                for z in subs:
                    if z & (x|y):
                        continue
                    checked += 1
                    assert any(rank[31^a]>2 or rank[31^(a|c)]>1
                               for a,c in ((x,y),(y,z),(z,x)))
    print('Whole-row five-vertex replacements rejected:',checked)


def check():
    graphs = weighted = stars = tests = 0
    for n in range(2,6):
        pairs = list(combinations(range(n),2))
        full = (1 << n)-1
        for mask in range(1 << len(pairs)):
            g = [0]*n
            for e in bits(mask):
                link(g,*pairs[e])
            if not triangle_free(g):
                continue
            graphs += 1
            rank,sets = profile(g)
            b = rank[full]
            for X in sets:
                if X.bit_count()<2:
                    continue
                h=star_test(g,X)
                wr=max(s.bit_count()+(s&X).bit_count() for s in sets)
                assert profile(h)[0][-1] == max(b+1,wr)
                weighted += 1
            for A,B,D in combinations_with_replacement(sets,3):
                rows = (A,B,D)
                union = A | B | D
                if rank[full ^ union] >= b-1:
                    continue
                if any(rank[full & ~(a|c)] >= b for a,c in combinations(rows,2)):
                    continue
                stars += 1
                h = claw(g,rows)
                hrank = profile(h)[0]
                assert triangle_free(h) and hrank[-1] == b+1
                if critical(h,hrank):
                    tests += 1
                    assert not A & B & D
                    for i,a in enumerate(rows):
                        assert rank[full ^ a] == b
                        for u in bits(a):
                            rest = [r for j,r in enumerate(rows) if j != i]
                            allowed = full & ~g[u] & ~(a ^ (1 << u))
                            assert any(not r >> u & 1 and rank[allowed & ~r] == b
                                       for r in rest) or (
                                not (rest[0]|rest[1]) >> u & 1 and
                                rank[allowed & ~(rest[0]|rest[1])] >= b-1)
                for i,r in enumerate(rows):
                    a,c = [R for j,R in enumerate(rows) if i != j]
                    P = a|c
                    if not independent(g,P):
                        continue
                    if not r & ~P:
                        assert rank[full ^ P] <= b-2
    print('Labelled bases of orders 2 through 5:',graphs)
    print('Weighted star constructions:',weighted)
    print('Admissible unordered claw rows, critical:',stars,tests)
    assert graphs and stars and tests and weighted
    example()
    distance_control()


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    check()
