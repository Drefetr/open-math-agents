"""LocalPairs.md. Direct projection checks, without any Ramsey table."""
from itertools import combinations, product
from random import Random
from cut_rewiring import edge, conflicts, powers


def inside(edges, v):
    return {e for e in edges if e<=v}


def prepare(v,g,a,x,u):
    bad = conflicts(v,g)
    w = v-a-x
    p = w-u
    assert not any(len(e-a)<2 and e<=a|w for e in bad)
    mandatory = {e-a for e in bad if e<=a|w and len(e-a)==2}
    n = {i:{j for j in w-{i} if edge(i,j) in g} for i in w}
    return p, mandatory, n


def exact(v,g,a,x,u):
    p,b,n = prepare(v,g,a,x,u)
    if any(e&u for e in b) or any(u&n[i]&n[j] for i,j in map(tuple,inside(g,u))):
        return None
    if any(p&n[i]&n[j] for i,j in map(tuple,b)):
        return None
    c = {}
    for i in u:
        groups = [n[i]&n[j]&p for j in u&n[i]]
        active = set().union(*groups)
        for y,z in map(tuple,inside(g,n[i]&p)):
            if n[y]&n[z]&p:
                active.update((y,z))
        adj = {y:[] for y in active}
        for block in groups:
            for y,z in combinations(block,2):
                adj[y].append((z,0))
                adj[z].append((y,0))
        for y,z in map(tuple,inside(g,active)):
            adj[y].append((z,1))
            adj[z].append((y,1))
        col = c[i] = {}
        for y in active:
            if y in col:
                continue
            col[y] = 0
            todo = [y]
            while todo:
                z = todo.pop()
                for j,t in adj[z]:
                    if j in col and col[j] != col[z]^t:
                        return None
                    if j not in col:
                        col[j] = col[z]^t
                        todo.append(j)
    f = inside(g,p) | {edge((i,0),(i,1)) for i in u}
    f.update(edge((i,t),y) for i in u for y,t in c[i].items())
    for i,j in map(tuple,inside(g,u)):
        tips = n[i]&n[j]&p
        if tips:
            y = next(iter(tips))
            f.add(edge((i,1-c[i][y]),(j,1-c[j][y])))
    return f


def verify(v,g,a,x,p,f,sites):
    # It suffices to test projections of size at most three, since
    # every original conflict has size at most three.
    bad = conflicts(v,g)
    new = conflicts(p|sites,f)
    if any(len(e)==3 and e&sites for e in new):
        return False
    for size in range(1,4):
        for s in combinations(p|sites,size):
            t = set(s)
            if inside(new,t):
                continue
            old = (t&p)|{i for i,j in t&sites}
            if len(old)!=size or inside(bad,old|a):
                return False
    return True


def brute(v,g,a,x,u):
    # Tiny oracle. Permit even contacts to non-neighbours. Bare new
    # edges allow at most one contact per point to a given pair and
    # at most a matching between any two pairs.
    p = v-a-x-u
    sites = set(product(u,(0,1)))
    f = inside(g,p)|{edge((i,0),(i,1)) for i in u}
    parts = [[set(),{edge(y,(i,0))},{edge(y,(i,1))}] for i in u for y in p]
    for i,j in combinations(u,2):
        e = [edge((i,h),(j,k)) for h,k in product(range(2),repeat=2)]
        parts.append([set(),*({r} for r in e),{e[0],e[3]},{e[1],e[2]}])
    return any(verify(v,g,a,x,p,f.union(*choices),sites) for choices in product(*parts))


def test_exact():
    rng = Random(151)
    counts = [0,0]
    for size in (1,2):
        for _ in range(25):
            u = set(range(size))
            v = u|{2,3}
            g = {edge(i,j) for i,j in combinations(v,2) if rng.random()<.55}
            if len(g)==6:
                continue
            f = exact(v,g,set(),set(),u)
            assert (f is not None)==brute(v,g,set(),set(),u)
            counts[f is not None]+=1
            if f is not None:
                assert verify(v,g,set(),set(),v-u,f,set(product(u,(0,1))))
    assert all(counts)
    print('Exact vs direct: rejected, accepted',counts)


def test_mixed():
    # Three single sites and one double. The 0-1 edge is originally
    # bare, and 1-2 has two common old tips.
    v = set(range(8))
    u = {0,1,2,3}
    p = v-u
    g = {edge(0,1),edge(1,2),edge(2,3)}|{edge(i,j) for i in (1,2) for j in (4,5)}
    g.update(edge(i,j) for i in (2,3) for j in (6,7))
    c = {0:{1:0},1:{0:0,2:0,4:1,5:1},2:{1:1,4:0,5:0,3:0,6:1,7:1},
         3:{2:1,6:0,7:0}}
    sites = {(i,0) for i in u}|{(3,1)}
    f = {edge((3,0),(3,1)),edge((0,0),(1,0)),edge((2,0),(3,1))}
    f.update(edge((i,h),j) for i,h in sites for j in p if c[i].get(j)==h)
    assert verify(v,g,set(),set(),p,f,sites)
    assert not verify(v,g,set(),set(),p,f-{edge((2,0),(3,1))},sites)
    g.remove(edge(0,1))
    f = exact(v,g,set(),set(),u)
    assert f and verify(v,g,set(),set(),p,f,set(product(u,(0,1))))


def controls():
    # Odd link, no active exterior pair.
    v = set(range(6))
    g = {edge(i,(i+1)%5) for i in range(5)}|{edge(i,5) for i in range(5)}
    f = exact(v,g,set(),set(),{5})
    assert f and verify(v,g,set(),set(),v-{5},f,{(5,0),(5,1)})
    # A surviving tip per cycle edge now forces the odd cycle.
    for i in range(5):
        v.add(6+i)
        g.update({edge(6+i,i),edge(6+i,(i+1)%5)})
    assert exact(v,g,set(),set(),{5}) is None
    # All-marked family, with an odd common obstruction.
    for t in (5,7):
        v = set(range(6*t))
        a,u,g = set(),set(),set()
        for i in range(t):
            h,j,p,q,r = range(t+5*i,t+5*i+5)
            a.add(r)
            u.add(h)
            for y,z,tips in [(i,(i+1)%t,(h,j)),(p,q,(h,r))]:
                g.add(edge(y,z))
                g.update(edge(m,b) for m in tips for b in (y,z))
        assert all(len(e)==3 for e in conflicts(v,g))
        f = exact(v,g,a,set(),u)
        assert f and verify(v,g,a,set(),v-a-u,f,set(product(u,(0,1))))
        assert exact(v,g,a,set(),u-{min(u)}) is None


def fixed_exterior():
    # At root 0 the edge 1-2 has exterior tips 3,4,5.
    v = set(range(11))
    g = {edge(1,2)}
    for i in (0,3,4,5):
        g.update((edge(i,1),edge(i,2)))
    # 3 and 4 must be nonadjacent because they share an edge.
    # Give 5 a mandatory neighbour and a separate old active odd cycle to 3.
    g.add(edge(5,6))
    for y,z in ((6,7),(7,8),(8,9),(9,10),(10,6)):
        tip = len(v)
        v.add(tip)
        g.update((edge(y,z),edge(3,y),edge(3,z),edge(tip,y),edge(tip,z)))
    labels = {3,4,5}
    assert all(len(e)==3 or e==edge(5,6) for e in conflicts(v,g))
    for d in powers(labels):
        f = exact(v,g,{0},labels-d,set(d))
        assert (f is not None)==(d<={4})
        if f is not None:
            assert verify(v,g,{0},labels-d,v-labels-{0},f,set(product(d,(0,1))))
    # Deleting point 6 clears both the mandatory contact at 5 and
    # the odd cycle at 3. It is cheaper than dropping either label.
    f = exact(v,g,{0},{6},labels)
    assert f and verify(v,g,{0},{6},v-labels-{0,6},f,set(product(labels,(0,1))))
    # A second instance where two labels 0 and 1 force equality of
    # the ends 2,5 of a three-edge active path only when kept together.
    v = set(range(9))
    g = {edge(0,1),edge(1,2),edge(1,5)}
    for y in range(2,5):
        g.update((edge(y,y+1),edge(0,y),edge(0,y+1),
                  edge(y+4,y),edge(y+4,y+1)))
    for d in powers({0,1}):
        f = exact(v,g,set(),{0,1}-d,set(d))
        assert (f is None)==(len(d)==2)


if __name__=='__main__':
    test_exact()
    test_mixed()
    controls()
    fixed_exterior()
    print('Mixed sites, common tips, inactive and active odd cycles, all-marked controls passed')
