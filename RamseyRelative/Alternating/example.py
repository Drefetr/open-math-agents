"""Exhaustive local controls for Example.md, with every choice of diagonals."""
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys

base = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(base))
from glue import graph, simple_tf, vertices

v,p = 0,1
R,B = [2,3],[4,5]
W = R+B
g = lambda w: w+4
guard = list(map(g,W))
a = lambda i,j: 10+2*i+j
P = list(range(6,14))
link = list(product(R,B))
fixed = [(v,p)]+[(p,g(w)) for w in W]+[(w,g(w)) for w in W]
for i,j in product(range(2),repeat=2):
    fixed += [(a(i,j),w) for w in (g(R[i]),g(B[j]),R[1-i] if i==j else B[1-j])]
extra = [(a(0,j),a(1,1-j)) for j in range(2)]


def mask(U):
    return sum(1<<i for i in U)


def independent(h,s):
    return all(not h[x]&s for x in vertices(s))


def build(closed=True,swap=False,reverse=False,diagonals=None):
    if diagonals is None:
        diagonals = extra if closed else []
    bare = fixed + diagonals
    h = graph(14,bare+link+[(v,w) for w in W])
    sides = []
    for colour in (0,1):
        kept = [(R[i],B[j]) for i,j in product(range(2),repeat=2)
                if int(i==j)^swap==colour]
        kept += [(v,w) for w in (R,B)[colour^swap^reverse]]
        sides.append(graph(14,bare+kept))
    return h,graph(14,bare),sides


def check(closed=True,diagonals=None):
    if diagonals is None:
        diagonals = extra if closed else []
    h,bare,_ = build(diagonals=diagonals)
    assert all(bool(h[x]&h[y]) != bool(bare[x]>>y&1)
               for x in range(14) for y in vertices(h[x]))
    assert all(independent(h,h[x]&h[y]) for x in range(14) for y in vertices(h[x]))
    assert all(h[x]>>y&1 or h[x]&h[y] for x,y in combinations(range(14),2)) == (len(diagonals)==2)
    sets = range(1<<14)
    safe = [s for s in sets if independent(bare,s)
            and all(independent(h,s&h[x]) for x in vertices(s))]
    assert max(s.bit_count() for s in safe)==5
    # Test precisely the root assignments with the alternating link fixed.
    for swap in (False,True):
        possible=[]
        for bits in range(16):
            ok=True
            for colour in (0,1):
                kept = [(R[i],B[j]) for i,j in product(range(2),repeat=2)
                        if int(i==j)^swap==colour]
                kept += [(v,w) for j,w in enumerate(W) if (bits>>j)&1==colour]
                ok &= simple_tf(graph(14,kept))
            if ok:
                possible.append(bits)
        assert possible==[3,12]
    outcomes = set()
    for swap,reverse in product((False,True),repeat=2):
        _,_,sides=build(closed,swap,reverse,diagonals)
        assert all(r|b==z and r&b==u for r,b,z,u in zip(*sides,h,bare))
        for colour,k in enumerate(sides):
            assert simple_tf(k) and k[v].bit_count()==3
            ind=[s for s in sets if independent(k,s)]
            assert max(s.bit_count() for s in ind)==5
            ext=[s for s in ind if not s&63]
            assert max(s.bit_count() for s in ext)==4
            top=[s for s in ext if s.bit_count()==4]
            assert mask(guard) in top
            for i,j in product(range(2),repeat=2):
                x,y = R[i],B[j]
                near=(mask(guard)^(1<<g(x))^(1<<g(y))) | (1<<a(i,j))
                assert near in ext and not near & (k[x]|k[y])
                assert max(s.bit_count() for s in ext if not s & (k[x]|k[y]))==3
            assert max(s.bit_count() for s in ind if not s&3)==5
            allowed=[[s for s in ext if all(not s&k[w] for w in [p]+shore)]
                     for shore in (R,B)]
            assert all(any(not (x|y)&u for u in top) for x,y in product(*allowed))
            # Remove v. Enumerate all possible new neighbourhoods and both
            # choices of the edge between the two new vertices.
            old=[s for s in ind if not s&1]
            maxima=[s for s in old if s.bit_count()==5]
            four=[s for s in old if s.bit_count()==4]
            stars=[s for s in old if all(s&u for u in maxima)]
            adj=[(x,y) for x,y in combinations(stars,2) if not x&y]
            non=[(x,y) for x,y in combinations_with_replacement(stars,2)
                 if all((x|y)&u for u in four)]
            outcomes.add((len(top),len(maxima),len(four),len(stars),len(adj),len(non)))
            if colour==swap:
                x,y=mask([p]+R),mask([B[1],a(0,0),a(0,1)])
            else:
                x,y=mask([p]+B),mask([R[0],a(0,0),a(1,0)])
            assert x in stars and y in stars and not x&y
            assert (mask(R) in stars)==(extra[0] in diagonals)
            assert (mask(B) in stars)==(extra[1] in diagonals)
    expected=[{(2,13,68,29,32,4)},
              {(1,9,60,28,137,43),(1,9,60,42,123,19)},
              {(1,6,53,38,324,125)}]
    assert outcomes==expected[len(diagonals)]
    print('Switch diagonals',diagonals,'safe maxima',sum(s.bit_count()==5 for s in safe))
    for row in sorted(outcomes):
        print('Exterior maxima, old 5-sets, old 4-sets, stars, adjacent, nonadjacent:',*row)


def check_one_side():
    # Index all four switches by their singleton W labels in this example.
    rows = [[1,3],[0,2,3],[0,1,3],[0,2]]
    core = [(v,p)] + [(p,g(w)) for w in W] + [(g(w),w) for w in W]
    core += [(w,10+i) for i,w in enumerate(W)] + [(10,13)]
    core += [(10+i,guard[j]) for i,row in enumerate(rows) for j in row]
    h = graph(14,core+link+[(v,w) for w in W])
    bare = graph(14,core)
    assert all(bool(h[x]&h[y]) != bool(bare[x]>>y&1)
               for x in range(14) for y in vertices(h[x]))
    assert all(independent(h,h[x]&h[y]) for x in range(14) for y in vertices(h[x]))
    safe = [s for s in range(1<<14) if independent(bare,s)
            and all(independent(h,s&h[x]) for x in vertices(s))]
    assert max(s.bit_count() for s in safe)==5
    for colour in (0,1):
        kept=[(R[i],B[j]) for i,j in product(range(2),repeat=2) if int(i==j)==colour]
        k=graph(14,core+kept+[(v,w) for w in (R,B)[colour]])
        assert simple_tf(k)
        old=[s for s in range(0,1<<14,2) if independent(k,s)]
        maxima=[s for s in old if s.bit_count()==5]
        four=[s for s in old if s.bit_count()==4]
        assert [s for s in four if not s&63]==[mask(guard)]
        near=[max(s.bit_count() for s in old if not s&(63|k[x]|k[y])) for x,y in link]
        assert near==[3,2,2,3]
        stars=[s for s in old if all(s&u for u in maxima)]
        adj=[(x,y) for x,y in combinations(stars,2) if not x&y]
        non=[(x,y) for x,y in combinations_with_replacement(stars,2)
             if all((x|y)&u for u in four)]
        if not colour:
            assert all(s&(1<<p) for s in stars)
        row=(len(maxima),len(four),len(stars),len(adj),len(non))
        assert row==[(10,53,12,0,0),(5,50,87,751,110)][colour]
        print('One-side control',('red','blue')[colour],*row)


def depth_control():
    # Delete the two switches labelled in R. Then toggle the only possible
    # diagonal. Every edge from the five-point boundary stays fixed.
    snapshots = set()
    for closed in (False,True):
        for h in build(closed)[2]:
            P0=mask(guard+[a(0,1),a(1,0)])
            old=P0|mask(W+[p])
            ext=[s for s in range(1<<14) if not s&~P0 and independent(h,s)]
            snapshots.add((tuple(h[w]&P0 for w in W+[p]),
                           tuple(s for s in ext if s.bit_count()>=3)))
            tops=[s for s in range(1<<14) if s.bit_count()==5
                  and not s&~old and independent(h,s)]
            assert all(s&mask(R+[p]) for s in tops)
            missed=[s for s in tops if not s&mask(B)]
            assert missed==([] if closed else [mask(R+[p,a(0,1),a(1,0)])])
            assert all(s&mask(R) and s&mask(B+[p]) for s in tops)
    assert len(snapshots)==1
    print('Two-switch control: identical rows and ranks 4,3. Misses without/with diagonal: 1/0')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    check()
    check(False)
    for e in extra:
        check(diagonals=[e])
    check_one_side()
    depth_control()
