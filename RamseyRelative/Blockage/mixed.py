"""Controls for Mixed.md with no graph packages or solver calls."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from glue import graph, simple_tf, vertices

v,p = 0,1
W = range(2,6)
def mask(items):
    return sum(1 << t for t in items)


def ind(h,s):
    return not any(h[x] & s for x in vertices(s))


def neighbourhood(h,s):
    t = 0
    for x in vertices(s):
        t |= h[x]
    return t


def subsets(s):
    while s:
        yield s
        s = (s-1) & s
    yield 0


def hall(h,u,w,skip=0):
    for z in subsets(u & ~skip):
        if z:
            assert (neighbourhood(h,z) & w).bit_count() >= z.bit_count() + bool(skip)


def data(extra):
    # The one-sign example in Alternating/Example.md. Optionally add
    # opposite-colour common neighbours on the two blue link edges.
    n = 16 if extra else 14
    contacts = [[1,3],[0,2,3],[0,1,3],[0,2]]
    core = [(v,p),(10,13)] + [(p,w+4) for w in W]
    core += [(w,w+i) for i in (4,8) for w in W]
    core += [(10+i,6+j) for i,row in enumerate(contacts) for j in row]
    red = [(0,2),(0,3),(2,5),(3,4)]
    blue = [(0,4),(0,5),(2,4),(3,5)]
    if extra:
        red += [(14,2),(14,4),(15,3),(15,5)]
    G = graph(n, core+red+blue)
    bare = graph(n, core)
    sides = [graph(n,core+q) for q in (red,blue)]
    assert all(simple_tf(h) for h in sides)
    for i in range(n):
        for j in vertices(G[i]):
            assert ind(G,G[i] & G[j])
            assert bool(G[i]&G[j]) != bool(bare[i] & (1 << j))
    return G,bare,sides


def private_checks(h,opp,s,a,c,P,top,count):
    # Reverse the two endpoints as well.
    aa,cc = a^1,c^1
    L = s & P
    first = [t for t in top if t & s == 1 << a]
    for t in first:
        assert t & 63 in (mask([p,a]),mask([p,a,aa]))
        if t & (1 << aa):
            count['lower'] += 1
            if not t & P & h[cc]:
                assert t & P & opp[a] & opp[cc]
        else:
            assert t & P & h[aa] and t & P & h[cc]
    for w in (aa,cc):
        X = h[w] & P & ~h[c] & ~neighbourhood(h,L)
        if all(t & X for t in first):
            u,z = L | X | (1<<c),mask([p,a,aa])
            assert not u & z and ind(h,u) and ind(h,z)
            assert all(u & t and z & t for t in top)
            count['row repairs'] += 1
    return first


def matching_checks(h,opp,bare,a,c,A,B,closest,count):
    u,w,f = A & ~B,B & ~A,A & B
    hall(h,u,w)
    hall(h,u ^ (1<<a),w ^ (1<<c))
    if closest:
        hall(h,u,w,1<<a)
        hall(h,w,u,1<<c)
        count['closest'] += 1
    count['pairs'] += 1
    # All triangles in the witness union are link edges with the
    # optional exterior centre. Try every allowed cross edge per triangle.
    G = [x|y for x,y in zip(h,opp)]
    choices = []
    for i,j,k in combinations(vertices(A|B),3):
        if G[i]>>j&1 and G[j]>>k&1 and G[k]>>i&1:
            t = mask([i,j,k])
            choices.append(list(product(vertices(t&u),vertices(t&w))))
    for edges in product(*choices):
        g = graph(len(h),edges)
        hall([x|y for x,y in zip(g,bare)],u,w)
        if choices:
            count['triangle choices'] += 1
    # The stated choice omits both matching edges unless the centre is shared.
    g = list(h)
    for i,j in [(a,c^1),(a^1,c)]:
        if not opp[i] & opp[j] & f:
            g[i] &= ~(1<<j)
            g[j] &= ~(1<<i)
    hall(g,u,w)


def run(extra):
    G,bare,sides = data(extra)
    sets = range(1<<len(G))
    safe = [s for s in sets if ind(bare,s)
            and all(ind(G,G[i] & s) for i in vertices(s))]
    count = Counter()
    for h,opp in (sides,sides[::-1]):
        old = [s for s in sets if not s&1 and ind(h,s)]
        for exterior in range(256):
            P = exterior << 6 | (3 << 14 if extra else 0)
            C = max(s.bit_count() for s in safe if not s & ~(P|63))
            assert C >= 4
            top = [s for s in old if s.bit_count()==C and not s & ~(P|63)]
            for s in old:
                if s & ~(P|63) or s & 2 or (s&63).bit_count()!=2:
                    continue
                a,c = vertices(s&63)
                if a>=4 or c<4 or not all(s & t for t in top):
                    continue
                count['stars'] += 1
                A = private_checks(h,opp,s,a,c,P,top,count)
                B = private_checks(h,opp,s,c,a,P,top,count)
                if A and B:
                    d = min((u^w).bit_count() for u,w in product(A,B))
                    for u,w in product(A,B):
                        matching_checks(h,opp,bare,a,c,u,w,(u^w).bit_count()==d,count)
    print('Added centres',extra,sorted(count.items()))


def transfer():
    from mixed_example import ROWS, MIXED, independent
    for b,expected_a,expected_c,chosen in (
            (6,(9,13),(5,),(5,9)),(7,(11,),(9,12),(9,11))):
        rows = ROWS[b]
        n = len(rows)
        pin = n+b
        E = mask(range(n,pin))
        a,c,*old = MIXED[b]
        L = mask(old)
        core = L & ~E
        bare = [(i,j) for i,row in enumerate(rows) for j in row]
        bare += [(i,pin) for i in range(n,pin)]
        blue = graph(pin+1,bare+[(0,2),(1,3)])
        red = graph(pin+1,bare+[(0,3),(1,2)])
        S = mask(MIXED[b])
        assert ind(blue,S)
        assert all(S&t for t in independent(blue,pin+1) if t.bit_count()==b+1)
        maxima = [s for s in independent(red,pin+1) if s.bit_count()==b+1]
        missing = [s for s in maxima if not core & s]
        assert all((s & mask([a,c])).bit_count()==1 for s in missing)
        for x,y,expected in ((a,c,expected_a),(c,a,expected_c)):
            contacts = mask(rows[y]) & ~neighbourhood(red,core)
            demands = {s & contacts for s in missing if s & (1<<x)}
            assert demands == {mask(expected)}
            if b==6:
                assert not mask(expected) & ~neighbourhood(red,L)
        star = core | mask(chosen)
        for shore in ((0,1),(2,3)):
            other = mask([pin,*shore])
            assert not star & other and ind(red,star) and ind(red,other)
            assert all(star & t and other & t for t in maxima)
        print('Transferred to red at cap',b+1,tuple(vertices(star)))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    run(False)
    run(True)
    transfer()
