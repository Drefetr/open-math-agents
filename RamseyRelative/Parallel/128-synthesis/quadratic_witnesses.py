"""Structural checks for QuadraticWitnesses.md, without a Ramsey table."""
from functools import lru_cache
from itertools import combinations
from cut_rewiring import edge, conflicts, powers


def selector(n, side):
    edges = set()
    vertices = set()
    marks = [(side, 'mark', i) for i in range(n)]
    for i, y in enumerate(marks):
        left, right = (side, 'left', i), (side, 'right', i)
        if i:
            edges.add(edge(left, y))
            edges.add(edge((side, 'right', i-1), left))
        if i+1 < n:
            edges.add(edge(y, right))
        if 0 < i < n-1:
            a, b = (side, 'a', i), (side, 'b', i)
            edges.update([edge(left,a), edge(a,b), edge(b,right)])
    vertices.update(*edges)
    return vertices, edges, marks


def graph_cover(vertices, edges):
    # Exact vertex cover, with arbitrary points already required.
    adj = {x: set() for x in vertices}
    for x,y in edges:
        adj[x].add(y)
        adj[y].add(x)

    @lru_cache(None)
    def solve(rem):
        if not rem:
            return 0
        x = max(rem, key=lambda i: len(adj[i] & rem))
        nbr = adj[x] & rem
        if not nbr:
            return 0
        return min(1+solve(rem-{x}), len(nbr)+solve(rem-nbr))

    def cost(required):
        return len(required)+solve(frozenset(vertices-required))
    return cost


def check(n):
    x, ex, bonus = selector(n,'X')
    y, ey, ports = selector(n,'Y')
    leaves = [('leaf',i) for i in range(n)]
    x.update(leaves)
    ex.update(edge(z,u) for z,u in zip(leaves,bonus))
    cx, cy = 3*n-3, 3*n-4
    xc, yc = graph_cover(x,ex), graph_cover(y,ey)
    for subset in powers(leaves):
        assert xc(subset) == cx+max(0,len(subset)-1)
    assert yc(set(ports)) == cy+1
    assert yc(set()) == cy
    for u in ports:
        assert yc(set(ports)-{u}) == cy

    a = [('a',i) for i in range(n)]
    lx = {('lx',i) for i in range(cx)}
    ly = {('ly',i) for i in range(cy)}
    labels = lx | ly | set(a)
    grid = {(i,j): ('w',i,j) for i in range(n) for j in range(n)}
    ext = x | y | set(grid.values())
    base = labels | ext
    g = ex | ey | {edge(z,u) for z in lx for u in x} | {edge(z,u) for z in ly for u in y}
    g.update(edge(i,j) for i,j in zip(a,leaves))
    for (i,j),w in grid.items():
        g.update([edge(w,a[i]), edge(w,ports[j]), edge(a[i],ports[j])])
    bad = conflicts(base,g)
    expect = {e | {z} for e in ex for z in lx} | {e | {z} for e in ey for z in ly}
    expect.update(edge(i,j) for i,j in zip(a,leaves))
    expect.update(frozenset([a[i],ports[j],w]) for (i,j),w in grid.items())
    assert bad == expect

    # Optimise covers by fixing the labels a_i and the covered ports y_j.
    # The full label groups are all-or-none by identical incidence. For the
    # Y graph use a cover containing exactly the prescribed ports.
    costs = {}
    for selected in powers(ports):
        excluded = set(ports)-selected
        forced = set(selected)
        for e in ey:
            if e & excluded:
                forced.update(e-excluded)
        assert not forced & excluded
        costs[selected] = min(yc(forced),cy+len(selected))
    table = []
    for omitted in powers(range(n)):
        needed = {leaves[i] for i in omitted}
        xbill = min(xc(needed),cx+len(needed))
        for selected, ybill in costs.items():
            private = {grid[i,j] for i in omitted for j in range(n) if ports[j] not in selected}
            table.append((n-len(omitted)+xbill+ybill+len(private),private))
    b = len(labels)
    assert min(c for c,_ in table) == b == 7*n-7
    for w in grid.values():
        assert min(c-(w in used) for c,used in table) == b-1

    full = base | set('vhlde')
    g.update(edge('h',z) for z in labels | {'v'})
    g.update(edge(u,w) for u,w in ['vd','ve','ld','le','de'])
    allbad = conflicts(full,g)
    assert allbad == bad | {edge('h',z) for z in labels | {'v'}} | {
        frozenset('vde'),frozenset('lde')}
    # Each 4-clique would have two adjacent tips at an edge.
    adj = {z:set() for z in full}
    for u,w in g:
        adj[u].add(w)
        adj[w].add(u)
    for u,w in g:
        assert all(edge(i,j) not in g for i,j in combinations(adj[u]&adj[w],2))
    top = ext | set('hld')
    residual = conflicts(full-{'v'}, {e for e in g if 'v' not in e})
    assert all(not e <= top for e in allbad | residual)
    assert residual == {e for e in allbad if 'v' not in e}
    # Padding changes the array by disjoint bare pairs only.
    extra = set()
    for i in range(6):
        label, leaf = ('new',i), ('extra',i)
        full.update([label,leaf])
        top.add(leaf)
        pair = edge(label,leaf)
        assert not any(pair & old for old in extra)
        extra.add(pair)
        g.update([pair,edge(label,'h')])
        allbad.update([pair,edge(label,'h')])
        assert conflicts(full,g) == allbad
        assert all(not e <= top for e in conflicts(full-{'v'}, {e for e in g if 'v' not in e}))
        assert (b+1+len(extra)+6)//7 == n
    print(n, 'cells, price', b+1, 'compulsory grid points', n*n, 'unpadded top', len(top)-len(extra))


if __name__ == '__main__':
    for n in (2,3,4,5):
        check(n)
