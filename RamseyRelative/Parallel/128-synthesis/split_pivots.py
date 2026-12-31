"""Controls for SplitPivots.md. Run with assertions enabled."""
from itertools import combinations
from cut_rewiring import safe, edge, powers, conflicts


def evaluate(v, g, columns):
    pivots = {0,1}
    labels = columns | pivots
    assert not any(e<=labels for e in g)
    rows = {i:{x for x in v if edge(i,x) in g} for i in labels}
    assert not rows[0]&rows[1]
    separated = True
    oldbad = conflicts(v,g)
    for i in pivots:
        for j in columns:
            assert not rows[i]&rows[j]
            union = rows[i]|rows[j]
            assert not any(e<=union for e in oldbad)
            assert not any(edge(k,x) in oldbad and edge(x,y) in g
                           for k in (i,j) for x in rows[k] for y in union)
            separated &= not any(edge(x,y) in g for x in rows[i] for y in rows[j])
    old = safe(v,g)
    c = max(map(len,old))
    result = set()
    for pool in powers(columns):
        if not pool:
            continue
        rem = v-pool
        out = {e for e in g if e<=rem}
        for i in pivots:
            for j in pool:
                out.update(edge((i,j),z) for z in rows[i]|rows[j]|{1-i})
        out.update(edge((0,j),(1,h)) for j in pool for h in pool
                   if j!=h and not rows[j]&rows[h])
        w = rem|{(i,j) for i in pivots for j in pool}
        assert len(w)==len(v)+len(pool)
        assert not any(all(edge(*p) in out for p in combinations(t,2))
                       for t in combinations(w,4))
        actual = max(map(len,safe(w,out)))
        def score(t):
            common = sum(all(rows[j]&rows[h] for h in (t&pool)-{j})
                         for j in t&pool)
            return len(t)+common-2
        upper = max([c]+[score(t) for t in old if pivots<=t])
        assert actual<=upper
        if separated:
            assert max(c,actual)==upper
        result.add((actual-c,upper-c))
    return result


if __name__=='__main__':
    # Every graph of pairwise intersections on three columns.
    cols = {2,3,4}
    for pairs in powers(list(combinations(cols,2))):
        vertices = set(range(5+len(pairs)))
        edges = {edge(x,i) for i,p in enumerate(pairs,5) for x in p}
        gaps = evaluate(vertices,edges,cols)
        if len(pairs)<3:
            assert max(y for x,y in gaps)==0
    # Common neighbour, incompatible pivots, and a marked column link.
    g = {edge(0,5),edge(5,6),edge(6,1),edge(2,7),edge(3,7),edge(4,7)}
    shared = evaluate(set(range(8)),g,cols)
    assert (1,1) in shared
    print('shared',shared)
    print('marked',evaluate(set(range(10)),g|{edge(2,8),edge(2,9),edge(8,9)},cols))
    # Legal pivot-column pair with an additional marked crossing edge.
    tri = {edge(i,j) for t in [(0,5,6),(2,7,8),(5,7,9)] for i,j in combinations(t,2)}
    print('crossing',evaluate(set(range(10)),tri,cols))
