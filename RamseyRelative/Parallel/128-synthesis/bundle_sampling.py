"""Finite tests for BundleSampling.md, independent of asymptotic estimates."""
from collections import Counter
from itertools import combinations, product
from cut_rewiring import edge, powers, safe


def grouped_sampling():
    # A triangle and two pendant edges give adjacent and nonadjacent users.
    v = set(range(5))
    g = {edge(0,1),edge(1,2),edge(2,0),edge(0,3),edge(1,4)}
    t = {2,3,4}
    users = {0,1}
    choices = safe(v,g)
    assert t in choices and max(map(len,choices))==len(t)
    count = 0
    # Include overlapping blocks and singleton alternatives.
    blocks = [a for a in powers(t) if a]
    for px,py in product(combinations(range(len(blocks)),2),repeat=2):
        patterns = {0:set(px),1:set(py)}
        if not all((t-set().union(*(blocks[j] for j in patterns[x])))|{x} in choices for x in users):
            continue
        for r in (2,3):
            actual = 0
            indices = sorted(set(px)|set(py))
            for colours in product(range(r),repeat=len(indices)):
                assignment = dict(zip(indices,colours))
                rank_sum = 0
                for i in range(r):
                    s = {x for x in users if all(assignment[j]==i for j in patterns[x])}
                    actual += int(s==users)
                    rank_sum += int(bool(s))
                assert rank_sum<=sum(len(blocks[j]) for j in indices)
            assert actual*r**3==r**(len(indices)+len(set(px)&set(py)))
            count += 1
    return count


def panel(r,b):
    alphabet = range(2*r)
    words = list(product(alphabet,repeat=r))
    modes = list(product(combinations(alphabet,2),repeat=r))
    k = 2**r
    h = len(words)
    assert b>=2
    g,tri = set(),set()
    def selector(key,n):
        u,l,z,p,q = [[(key,s,i) for i in range(n)] for s in 'ulzpq']
        for i in range(n-1):
            g.update([edge(l[i],z[i]),edge(u[i],l[i]),edge(z[i],u[i+1])])
        for i in range(1,n-1):
            g.update([edge(z[i-1],p[i]),edge(p[i],q[i]),edge(q[i],l[i])])
        def select(j=None):
            i = 0 if j is None else j
            return (set(l[:i]+z[i:n-1]+p[1:min(i+1,n-1)]+q[i+1:n-1])
                    |(set() if j is None else {u[j]}))
        return u,select
    rows = {w:selector(('R',w),b+1) for w in words}
    cols = {w:selector(('C',w),b) for w in words}
    controls = [selector(('M',i),len(modes)+1) for i in range(h+1)]
    for ports,_ in controls:
        for w in words:
            for y in cols[w][0]:
                g.add(edge(ports[-1],y))
        for j,mode in enumerate(modes):
            allowed = set(product(*mode))
            for w in words:
                targets = [rows[w][0][-1]] if w in allowed else cols[w][0]
                for y in targets:
                    g.add(edge(ports[j],y))
    bundles = []
    for j,mode in enumerate(modes):
        allowed = set(product(*mode))
        matching = {(a,z) for a,z in product(allowed,repeat=2) if all(x!=y for x,y in zip(a,z))}
        assert len(matching)==len({a for a,z in matching})==len({z for a,z in matching})==k
        for i,l in product(range(b),repeat=2):
            cells = []
            for a,z in matching:
                x,y = rows[a][0][i],cols[z][0][l]
                t = ('tip',x,y)
                tri.add(frozenset((x,y,t)))
                g.update((edge(x,y),edge(x,t),edge(y,t)))
                cells.append((x,y,t))
            assert len(set().union(*cells))==3*k
            bundles.append((j,i,l,allowed,cells))
    tips = {t for *_,cells in bundles for x,y,t in cells}
    assert len(tips)==(2*r*(2*r-1))**r*b*b
    # Representative sample of assignments of opposite endpoints to bundles.
    loads = Counter(i%len(bundles) for i in range((b*h)**2))
    assert k<=min(loads.values())<=max(loads.values())<=2*k
    for i in range((b*h)**2):
        for x,y,t in bundles[i%len(bundles)][-1]:
            g.add(edge(('outside',i),t))
    adj = {v:set() for v in set().union(*g)}
    for a,z in g:
        adj[a].add(z)
        adj[z].add(a)
    marked = set()
    found = set()
    for e in g:
        a,z = e
        common = adj[a]&adj[z]
        if common:
            marked.add(e)
            assert not any(adj[t]&common for t in common)
            found.update(e|{t} for t in common)
    assert found==tri
    bad = tri|(g-marked)
    rank = h*(4*b-3)+(h+1)*2*len(modes)+len(tips)
    def state(j,i,l,allowed,cells):
        s = tips-{t for x,y,t in cells}
        for w in words:
            s.update(rows[w][1](i if w in allowed else b))
            s.update(cols[w][1](l if w in allowed else None))
        for _,select in controls:
            s.update(select(j))
        assert len(s)==rank and not any(e<=s for e in bad)
        assert all(x in s and y in s and t not in s for x,y,t in cells)
        return s
    base = state(len(modes),0,0,set(),[])
    for data in bundles:
        s = state(*data)
        assert all(t in base and x not in base and y not in base for x,y,t in data[-1])
    return rank,len(bundles),k


if __name__=='__main__':
    print('weighted overlaps',grouped_sampling())
    for args in ((1,2),(1,4),(2,2)):
        print('panel rank, bundles, multiplicity',panel(*args))
