"""Local checks for OverlapPaths, using no fixed-cap extremal search."""
from itertools import combinations, product
from random import Random
from few_pairs import template, square_free
from return_slots import edge, independent
from seed_payment import subsets, conflicts

rng = Random(151)


def path_test():
    valid = 0
    for _ in range(500):
        nodes = range(8)
        allowed = set()
        for e in rng.sample(list(product(range(4), range(4,8))), 9):
            if square_free(allowed | {e}):
                allowed.add(e)
        rows, adj = template(8,allowed)
        meet = {edge(i,j) for i,j in combinations(nodes,2) if rng.random() < .2
                and (i,j) not in allowed}
        # Remove each overlap that closes a short path.
        reach = {v:{v} for v in nodes}
        for _ in range(3):
            reach = {v:reach[v] | {y for i,j in allowed for x,y in [(i,j),(j,i)]
                                   if x in reach[v]} for v in nodes}
        far = {edge(i,j) for i,j in meet if j not in reach[i]}
        for u,v in adj:
            assert not any(edge(i,j) in far for i in rows[u] for j in rows[v])
        valid += bool(far)
    assert valid
    return valid


def uniform_contacts():
    # Exercise the majority and pigeonhole steps even when the new
    # vertices have miscellaneous extra contacts on the other shore.
    for a in range(1,5):
        size = 2*a*(a-1)+a*2**(2*a)
        for _ in range(10):
            assignments = [i for i in (0,1) for _ in range(rng.randint(a,2*a))]
            sides = []
            for side in (0,1):
                pool = set(range(size))
                rows = [pool - set(rng.sample(range(size),a-1)) if i==side
                        else {x for x in pool if rng.randrange(2)}
                        for i in assignments]
                counts = {}
                for x in pool:
                    mask = frozenset(i for i,row in enumerate(rows) if x in row)
                    counts[mask] = counts.get(mask,0)+1
                required = {i for i,j in enumerate(assignments) if side==j}
                sides.append(next(mask for mask,n in counts.items()
                                  if n>=a and mask>=required))
            left,right = sides
            assert len(left | right)==len(assignments)
            assert (max(len(left),len(right))>2*a or len(left-right)>a
                    or len(right-left)>a or len(assignments)<=3*a)


def build(a,b):
    verts, edges = set(), set()
    def new():
        v = len(verts)
        verts.add(v)
        return v
    def pair():
        x,y = new(),new()
        edges.add(edge(x,y))
        return x,y
    roots, ports, neutral = [], {}, []
    trees = {}
    for i in range(2*a):
        root = new()
        roots.append(root)
        x,y = [root],[None]
        for _ in range(2*b):
            u,v = pair()
            x.append(u)
            y.append(v)
        for j in range(b):
            tri = [x[j],y[2*j+1],y[2*j+2]]
            edges.update(edge(u,v) for u,v in combinations(tri,2))
        neutral.append(x[-1])
        trees[i] = x,y
        for j in range(b):
            ports[i,j] = x[b+j]
    pools = [[],[]]
    guards = []
    for side in (0,1):
        group = range(side*a,(side+1)*a)
        for j in range(b):
            z,mate = pair()
            pools[side].append(z)
            edges.update(edge(mate, ports[i,j]) for i in group)
            for i,h in combinations(group,2):
                u,v = pair()
                edges.update([edge(u,ports[i,j]),edge(v,ports[h,j])])
                guards.append((u,v,ports[i,j],ports[h,j]))
    bad = conflicts(verts,edges)
    assert sum(len(e)==3 for e in bad)==2*a*b
    assert all(edge(u,v) in bad for u,v,_,_ in guards)
    cap = (len(verts)+len(roots))//2
    contact = set(neutral + pools[0]+pools[1])
    labels = [set(pools[i//a])|{x} for i,x in enumerate(neutral)]
    assert independent(contact,edges)

    def check(choices):
        s = set()
        for i,j in enumerate(choices):
            x,y = trees[i]
            path = set()
            if j is not None:
                node = b+j
                while True:
                    path.add(node)
                    if not node:
                        break
                    node = (node-1)//2
            s.update(x[t] if t in path else y[t] for t in range(len(x))
                     if t or t in path)
        for side,zs in enumerate(pools):
            for j,z in enumerate(zs):
                s.add(z if j in choices[side*a:(side+1)*a] else z+1)
        for u,v,l,r in guards:
            assert not (l in s and r in s)
            s.add(v if l in s else u)
        assert independent(s,bad)
        assert len(s)==cap-choices.count(None)
        return s & contact

    for missed in subsets(range(2*a)):
        hits = check([None if i in missed else b for i in range(2*a)])
        assert all(bool(hits & lab)==(i not in missed) for i,lab in enumerate(labels))
    for i in range(2*a):
        for j in range(b):
            hits = check([j if h==i else b for h in range(2*a)])
            assert hits & labels[i] == {pools[i//a][j]}
    for side in (0,1):
        for group in combinations(range(b),a):
            hits = check(list(group)+[None]*a if side==0 else [None]*a+list(group))
            assert hits=={pools[side][j] for j in group}
    for _ in range(100):
        u,v = rng.sample(range(b),a),rng.sample(range(b),a)
        assert check(u+v)=={pools[0][j] for j in u}|{pools[1][j] for j in v}
    # Verify the installation at equality using the actual forbidden sets.
    for i in range(a):
        l,r = pair()
        m = new()
        for x,row in [(l,labels[i]),(r,labels[i+a]),(m,labels[i]|labels[i+a])]:
            edges.update(edge(x,y) for y in row)
    out = conflicts(verts,edges)
    assert out==bad | {e for e in edges if max(e)>=len(verts)-3*a}
    # Exhaust the local miss and site costs for one shore of the tree
    # and one matched pair of rows.
    for choices in product(range(min(b,3)),repeat=a):
        lost = len(set(choices))+sum(i==j for i,j in combinations(choices,2))
        assert lost>=a
    for left,right in product((False,True),repeat=2):
        for x,y,z in product((0,1),repeat=3):
            if x*y or (x+z and left) or (y+z and right):
                continue
            assert x+y+z<=2-left-right
    return len(verts),cap


if __name__ == "__main__":
    uniform_contacts()
    print("schedules retaining overlap:", path_test())
    for a,b in [(2,5),(2,36),(3,7)]:
        print("installed order and original cap:", build(a,b))
