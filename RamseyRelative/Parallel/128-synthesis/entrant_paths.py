"""Local controls for EntrantPaths.md. Run with assertions enabled."""
from itertools import combinations, product
from cut_rewiring import conflicts, edge, safe, powers
from boundary_forests import matching


def audit(g,t,labels):
    v = set().union(*g)
    assert not any(all(edge(i,j) in g for i,j in combinations(f,2))
                   for f in combinations(v,4))
    bad = conflicts(v,g)
    sets = safe(v,g)
    c = max(map(len,sets))
    tops = [w for w in sets if len(w)==c]
    assert t in tops and not t&labels and not any(e<=labels for e in g)
    blocks = {i:[f-{i} for f in bad if i in f and f-{i}<=t] for i in labels}
    for i,rows in blocks.items():
        assert len(rows)==2 and not rows[0]&rows[1]
        assert not any(edge(a,j) in g for a in rows[0]|rows[1] for j in labels-{i})
    cases = []
    checks = 0
    two = False
    for s in tops:
        b = sorted(s&labels)
        if not b:
            continue
        e = s-labels-t
        assert len(e)>=len(b)
        cases.append((s&labels,e))
        choices = [list(product(*(f-s for f in blocks[i]))) for i in b]
        for p in product(*choices):
            owner = {x:i for i,pair in zip(b,p) for x in pair}
            restored = set(owner)
            records = []
            for f in bad:
                if f<=(s-labels)|restored:
                    two |= len(f&e)==2
                    options = [(owner[x],y) for x,y in product(f&restored,f&e)]
                    assert options
                    records.append(options)
            for proj in product(*records):
                rows = [{y for i,y in proj if i==j} for j in b]
                assert matching(rows)==len(b)
                checks += 1
    for collection in powers(range(len(cases))):
        if not collection:
            continue
        u = set().union(*(cases[k][0] for k in collection))
        q = len(set().union(*(cases[k][1] for k in collection)))
        r = max(len(cases[k][1]) for k in collection)
        assert len(u)<=r*q*(4*r+q+1)
    return cases,checks,two


def edges(*pairs):
    return {edge(x,y) for x,y in pairs}


if __name__=="__main__":
    base = edges((4,0),(4,1),(5,2),(5,3))
    # One extra, 6, can pay for either label in different maxima.
    g = base|edges((6,0),(6,2),(0,2))
    cases,n,_ = audit(g,set(range(4)),{4,5})
    assert ({4},{6}) in cases and ({5},{6}) in cases
    # Actual triangles using two extras, plus bare contacts.
    h = base|edges((6,1),(7,3),(6,7),(6,0),(6,2),(7,0),(7,2))
    cases,m,two = audit(h,set(range(4)),{4,5})
    assert ({4,5},{6,7}) in cases and two
    # Two alternative omissions in each of two triangle blockers.
    k = edges((0,1),(2,3))|{edge(i,x) for i in (4,5) for x in range(4)}
    _,p,_ = audit(k,set(range(4)),{4})
    print("projections for shared / two-extra / alternative omissions",n,m,p)
