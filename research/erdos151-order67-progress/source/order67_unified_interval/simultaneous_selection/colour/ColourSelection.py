"""Integer and rational replay of ColourSelection.md, standard Python 3."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import json

if not __debug__:
    raise SystemExit("Run with assertions enabled")

# T12(66-i), using the project overlap checks.
FLOOR = (381,365,350,334,319,303,289,275,261,250,237,225,213,201)
E = tuple(2*(i*i+t)-12*i for i,t in enumerate(FLOOR))


def repaint():
    """All nonbipartite triangle-free links on <=6, padding isolates."""
    cycle = [(i,(i+1)%5) for i in range(5)]
    checked = 0
    for extra in [[], [(0,5)], [(0,5),(2,5)]]:
        edges = cycle + extra
        gaps = [(u,v) for u in range(6) for v in range(u)
                if (u,v) not in edges and (v,u) not in edges]
        for bits in product(range(2), repeat=len(edges)):
            legal = [s for s in product(range(2), repeat=6)
                     if all(1 <= s[u]+s[v]+c <= 2
                            for (u,v),c in zip(edges,bits))]
            assert any(all(not (p[u]==q[u] and p[v]==q[v] and p[u]!=p[v])
                           for u,v in gaps) for p in legal for q in legal)
            checked += 1
    assert checked == 224


def profile(b,h,j,star=False):
    """Upper scores averaged over insertion rank. No LP prices."""
    width = 2*b+h
    if b < 8:
        return 55*width-2*min(E[b:b+h+1])+Fraction(49,4)*max(0,h-7)
    values = []
    for s in range(h-j,h+1):
        def score(u,v):
            return (55*(width-2*(s-u-v))
                    -min(E[b+u:b+h+1])-min(E[b+v:b+h+1]))
        if s == 5:
            if j <= 1:
                bound = max(score(1,3),score(2,2))
            elif j == 2:
                bound = score(2,3)
            else:
                bound = score(3,3)
        elif s == 4 and star:
            bound = score(1,1)
        elif s == 2 and s == h-j:
            bound = score(0,1)
        elif s == 2 and ((j == h >= 3) or (h == 4 and j == 3 and not star)):
            bound = Fraction(2*score(1,1)+score(0,0),3)
        else:
            bound = score(s//2,s//2)
        values.append(bound)
    result = Fraction(sum(values),j+1)
    if b == 9 and h == 4 and j == 0 and not star:
        assert score(2,2)-score(1,2) == 104
        result -= 49
    return result


def verify():
    repaint()
    assert E == (762,720,684,650,622,596,578,564,554,554,554,560,570,584)
    assert all(E[i+1]-E[i] < 110 for i in range(13))
    maxima = []
    for b in range(14):
        best = max(profile(b,h,j,star)
                   for h in range(14-b) if h != 1
                   for j in range(h+1 if b >= 8 else 1)
                   for star in ([False,True] if h==4 else [False]))
        assert 12*best <= (-1269 if b<6 else 492 + 694*max(0,b-9))
        maxima.append(str(best))
    print("224 repaints, maximum score by b",maxima)
    table = []
    for H in range(30,44):
        need = 1269*(67-H)-492*H
        x = (need+693)//694
        assert 694*(x-1)<need<=694*x
        table.append(dict(H=H, X_min=x, gap_at_predecessor=need-694*(x-1)))
    assert table == json.loads(Path(__file__).with_suffix('.json').read_text())
    print("Colourable X floors at H=30..43", [row["X_min"] for row in table])


if __name__ == '__main__':
    verify()
