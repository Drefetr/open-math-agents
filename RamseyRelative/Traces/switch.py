"""Exact checks of mixed splices, using the standard library. See Switch.md."""
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from glue import alpha, simple_tf, graph, edge, vertices


def restrict(h, s):
    ids = list(vertices(s))
    return graph(len(ids), ((i,j) for i,j in combinations(range(len(ids)),2)
                           if h[ids[i]] >> ids[j] & 1))


def free(h, s):
    return all(not (h[i] & s) for i in vertices(s))


def profile(h, s):
    return alpha(restrict(h, s))


def empty_cross(h, first):
    return all(not (h[i] & ~first) for i in vertices(first))


def extra(h, sectors, p):
    """Sector order U+, U-, V+, V-. Plus is bit 0, minus is bit 1."""
    n = len(h)
    assert simple_tf(h) and p >= 1
    assert all(free(h,b) for b in sectors)
    assert not any(b & c for b,c in combinations(sectors,2))
    out = list(h)+[0]*(4*p)
    for i in range(p):
        u, v = n+4*i, n+4*i+2
        edge(out,u,u+1)
        edge(out,v,v+1)
        for bit in (0,1):
            for a in vertices(sectors[bit]):
                edge(out,a,v+bit)
            for a in vertices(sectors[2+(1-bit)]):
                edge(out,a,u+bit)
            for j in range(p):
                edge(out,u+bit,n+4*j+2+(bit ^ (i>j)))
    return tuple(out)


def six(h, sectors, p):
    whole = (1<<len(h))-1
    return max(alpha(h),p+max(profile(h,whole^b) for b in sectors),
               p+1+max(profile(h,whole^(sectors[s]|sectors[s+2])) for s in (0,1)))


def splice(h, slots):
    """Each slot is (side, plus mask, minus mask), from left to right."""
    out = list(h)
    for i,(side,positive,negative) in enumerate(slots):
        if side:
            continue
        for j,(other,p,m) in enumerate(slots):
            if not other:
                continue
            for a,b in ((positive, p if i<j else m),(negative, m if i<j else p)):
                for x,y in product(vertices(a),vertices(b)):
                    edge(out,x,y)
    return tuple(out)


def cuts(h, first, slots):
    """No independent set of the joined graph is enumerated here."""
    whole = (1<<len(h))-1
    second = whole^first
    assert empty_cross(h,first)
    assert sum(p+m for _,p,m in slots) == sum(p|m for _,p,m in slots)
    neutral = whole
    for side,p,m in slots:
        assert not p & m
        assert not ((p|m) & ~(second if side else first))
        assert not ((p|m) & ~neutral)
        neutral ^= p|m

    def value(mask):
        return profile(h,mask & first) + profile(h,mask & second)
    best = max(value(neutral|first),value(neutral|second))
    size = len(slots)
    for i in range(size+1):
        for j in range(i,size+1):
            for initial,bit in product((0,1),repeat=2):
                allowed = neutral
                for k,(side,p,m) in enumerate(slots):
                    if side == (initial ^ (i<=k<j)):
                        # RBR gives (s,-s,-s). BRB gives (s,s,-s).
                        use = bit ^ (k >= (i if initial==0 else j))
                        allowed |= (p,m)[use]
                best = max(best,value(allowed))
    return best


def sector_checks():
    # Exhaust all traces on four disjoint labelled sectors.
    n = 4
    count = 0
    for p in range(1,6):
        out = extra((0,)*n, [1,2,4,8], p)
        assert simple_tf(out)
        for trace in range(1<<n):
            allowed = ((1<<len(out))-1) ^ 15
            for x in vertices(trace):
                allowed &= ~out[x]
            expected = 0 if trace == 15 else p + int(not (trace & 5) or not (trace & 10))
            assert profile(out,allowed) == expected
            count += 1

    # Actual old graphs. Include a neutral vertex or multiple vertices in a sector.
    checks = 0
    for mask in range(1<<6):
        pairs = list(combinations(range(4),2))
        h = graph(4,(pairs[i] for i in vertices(mask)))
        if not simple_tf(h):
            continue
        for labels in product(range(5),repeat=4):
            sectors = [sum(1<<i for i,label in enumerate(labels) if label==j)
                       for j in range(4)]
            if not all(free(h,b) for b in sectors):
                continue
            p = 1 + checks%2
            out = extra(h,sectors,p)
            assert simple_tf(out) and six(h,sectors,p) == alpha(out)
            checks += 1
    print(f'New-slot traces {count}, six-deficit comparisons {checks}')


def cut_checks():
    # Arbitrary side graphs on three plus three vertices. The seventh vertex
    # is neutral on side U and can be adjacent to old U vertices.
    count = 0
    pairs = list(combinations([0,1,2,6],2))+list(combinations([3,4,5],2))
    for mask in range(1<<len(pairs)):
        h = graph(7,(pairs[i] for i in vertices(mask)))
        if not simple_tf(h):
            continue
        for left in combinations(range(6),3):
            order = iter([0,1,2])
            other = iter([3,4,5])
            slots = []
            for k in range(6):
                side = int(k not in left)
                x = next(other if side else order)
                slots.append((side, (1<<x) if x%2 else 0, (1<<x) if not x%2 else 0))
            out = splice(h,slots)
            assert cuts(h,71,slots) == alpha(out)
            count += 1
    print(f'Mixed profile contractions {count}')


def attachments(red,blue,vertical,triangles,safe):
    # Give each prism three contacts to the same core triangle a,b,c.
    a,b,c = 12,13,14
    core = list(combinations((a,b,c),2))
    cr,cb = set(),set()
    expected = set(triangles) | {(a,b,c)}
    for i in range(2):
        t,x,y = 8+i,4+2*i,5+2*i
        cr.update(((t,a),(x,c),(y,a)))
        cb.update(((t,b),(x,b),(y,c)))
        expected.update(((t,a,b),(x,b,c),(y,a,c),(x,y,c)))
    edges = red|blue|set(vertical)|set(core)|cr|cb
    h = graph(15,edges)
    assert {(x,y,z) for x,y,z in combinations(range(15),3)
            if h[x]>>y&1 and h[x]>>z&1 and h[y]>>z&1} == expected
    assert all(not (h[x]&h[y]&h[z]) for x,y,z in expected)
    assert {(x,y) for x,y in edges if not (h[x]&h[y])} == set(vertical)
    avoiding = 15 | (3<<10)
    assert safe(avoiding) and avoiding.bit_count()==6
    assert not any(avoiding>>x&1 for x,_ in cr|cb)
    for colours in product((0,1),repeat=3):
        for choice in range(8):
            if choice==7 and len(set(colours))==1:
                continue
            for side,internal,links in ((0,red,cr),(1,blue,cb)):
                part = {e for e,bit in zip(core,colours) if bit==side}
                f = graph(15,internal|links|part|set(vertical))
                assert simple_tf(restrict(f,4095|(choice<<12)))


def prism():
    # Vertex labels 0..7 are primary pairs. 8..11 are the tips.
    triangles = [(2*i,2*i+1,8+i) for i in range(4)]
    vertical = [(x,x+4) for x in range(4)] + [(8,10),(9,11)]
    edges = set(vertical)
    red,blue = set(),set()
    for i,(x,y,z) in enumerate(triangles):
        (same,opp) = (red,blue) if i<2 else (blue,red)
        same.add((x,y))
        opp.update(((x,z),(y,z)))
    h = graph(12,edges|red|blue)
    assert {(x,y,z) for x,y,z in combinations(range(12),3)
            if h[x]>>y&1 and h[x]>>z&1 and h[y]>>z&1} == set(triangles)
    bare = {(x,y) for x,y in edges|red|blue if not (h[x]&h[y])}
    assert bare == edges
    def safe(mask):
        return (all(not (mask>>x&mask>>y&1) for x,y in edges)
                and all(not (mask>>x&mask>>y&mask>>z&1) for x,y,z in triangles))
    assert max(s.bit_count() for s in range(1<<12) if safe(s)) == 6
    attachments(red,blue,vertical,triangles,safe)
    sides = [graph(12,edges|colour) for colour in (red,blue)]
    assert all(simple_tf(f) and alpha(f)==6 for f in sides)
    # U includes the first two primaries and last two tips, V the rest.
    # The two vertical tip edges are retained independently of the splice.
    first = 15 | (3<<10)
    slots = [(int(i>=2), 1<<(2*i), 2<<(2*i)) for i in [0,2,1,3]]
    sectors = [5,10,80,160]
    for left,right in ((0,1),(0,0),(1,1)):
        base = graph(12,((x,y) for x,y in combinations(range(12),2)
                     if (first>>x&1)==(first>>y&1) and
                     sides[left if first>>x&1 else right][x]>>y&1))
        glued = list(splice(base,slots))
        for x,y in vertical[-2:]:
            edge(glued,x,y)
        glued = tuple(glued)
        assert simple_tf(glued)
        assert cuts(base,first,slots)-2 == alpha(glued)
        out = extra(glued,sectors,1)
        assert simple_tf(out)
        assert six(glued,sectors,1)==alpha(out)==(6 if left!=right else 7)
        if left!=right:
            assert all(profile(out,4095|(d<<12))<=6 for d in range(16))
        print(f'Prism colours {left},{right}: old alpha {alpha(glued)}, '
              f'new alpha {alpha(out)}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    prism()
    sector_checks()
    cut_checks()
