"""Controls for ColourMatchings.md. No search by Ramsey order."""
from fractions import Fraction
from itertools import combinations, permutations, product
from cut_rewiring import conflicts, edge, powers, safe
from three_vetoes import board, neighbours
from growing_vetoes import triangles


def probability(r, cells):
    b = sum(x!=u and y!=v for (x,y),(u,v) in combinations(cells,2))
    return 1-Fraction(len(cells),r)+Fraction(b,r*(r-1))


def injections():
    for cells in powers(set(product(range(2), repeat=2))):
        for r in range(2,9):
            samples = list(permutations(range(r),2))
            n = sum(all(p[x]!=y for x,y in cells) for p in samples)
            assert Fraction(n,len(samples))==probability(r,cells)
    for r in range(2,9):
        assert probability(r,cells)==Fraction((r-2)*(r-3),r*(r-1))


def simultaneous(near):
    # Each cone contributes a selected edge once its centre is vetoed.
    # A common tip 13 and its leaf 14 permit a distance-four control.
    extra = {edge(13,x) for x in (8,9,11,12,14)} if near else set()
    g = board() | triangles(7) | triangles(10) | extra
    h = g-{edge(0,1)}
    v = set().union(*g)
    assert not any(all(edge(x,y) in g for x,y in combinations(s,2))
                   for s in combinations(v,4))
    first = {edge(2,7),edge(2,10)}
    h0 = h|first
    assert conflicts(v,h0)==conflicts(v,h)|first
    base = set(range(7))
    other = v-base
    cap = sum(max(map(len,safe(s,{e for e in g if e<=s}))) for s in (base,other))
    ws = [w for w in safe(v,h0) if len(w)>cap]
    assert ws and all({0,1,2,8,9,11,12}<=w and not w&{7,10} for w in ws)
    cells = {(x,y) for x,y in product(range(2),repeat=2)
             if not neighbours(h,8+x)&neighbours(h,11+y)}
    assert len(cells)==(0 if near else 4)
    for r in (2,3,4,5):
        count = 0
        for p in permutations(range(r),2):
            new = {edge(8+x,11+y) for x,y in cells if p[x]==y}
            assert conflicts(v,h0|new)==conflicts(v,h0)|new
            count += any(not any(e<=w for e in new) for w in ws)
        assert Fraction(count,r*(r-1))==probability(r,cells)
    return len(ws),len(cells)


def cycle():
    # Four disjoint cones, both ordinary colours occupied at each.
    # Check all four matchings at once, including a nontrivial permutation.
    g = board()
    centres = [7,10,13,16]
    for i in centres:
        g |= triangles(i)
    v = set().union(*g)
    h = g-{edge(0,1)}
    first = {edge(2,i) for i in centres}
    cross = {edge(i+1+x,j+1+(x ^ int(i==7 and j==10)))
             for i,j in product(centres[::2],centres[1::2]) for x in range(2)}
    assert len(cross)==8
    assert conflicts(v,h|first|cross)==conflicts(v,h)|first|cross


if __name__=="__main__":
    injections()
    cycle()
    print("witnesses and eligible cells, far / distance four:",
          simultaneous(False),simultaneous(True))
