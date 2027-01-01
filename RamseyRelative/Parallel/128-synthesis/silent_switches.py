"""Local checks for SilentSwitches. No search over host graphs."""
from itertools import combinations, product
from protected_payment import host, edge, safe, subsets, price


def build(h):
    m = 2**h
    B, W, edges, triangles = {"z"}, set(), set(), set()
    pairs, paths = [], []
    for v in range(1, m):
        pair = (f"c{v}.0", f"c{v}.1")
        pairs.append(pair)
        edges.add(edge(*pair))
    for i in range(m):
        a, b, x, y, p, t, r = [f"{letter}{i}" for letter in "abxyptr"]
        pairs.append((a, b))
        B.update([p, t, r])
        W.update([x, y])
        edges.add(edge(r, y))
        path = {}
        j = i+m
        while j > 1:
            path[j//2] = j % 2
            j //= 2
        paths.append(path)
        ts = [(a,b,t), (a,b,x), (a,x,y), (a,x,p), (b,x,"z")]
        ts += [(b,x,pairs[v-1][side]) for v,side in path.items()]
        for tri in ts:
            triangles.add(frozenset(tri))
            edges.update(edge(*p) for p in combinations(tri, 2))
    return B, W, edges, triangles, pairs, paths


def check(h):
    B, W, edges, triangles, pairs, paths = build(h)
    m = 2**h
    bad = host(edges)
    assert {f for f in bad if len(f) == 3} == triangles
    assert len(set.union(set(B), W, *map(set, pairs))) == 9*m-1
    assert safe(bad, W | {"z"})
    for i in range(m):
        x, b = f"x{i}", f"b{i}"
        common = {v for v in B if edge(x,v) in edges and edge(b,v) in edges}
        assert common == {"z"}
    for J in subsets(range(m)):
        if J:
            branches = sum({paths[i][v] for i in J if v in paths[i]} == {0,1}
                           for v in range(1,m))
            assert branches == len(J)-1
    assert sum(2**(-len(path)) for path in paths) == 1
    if h == 1:
        for row in product(*pairs):
            F = set(row) | B
            assert len(F) == 5*m and safe(bad, F)
            for X in subsets(W):
                assert price(bad,F,X) == len(X)
        # A larger safe set would contain one of size 5m+1.
        V = set.union(set(B), W, *map(set,pairs))
        assert not any(safe(bad,set(S)) for S in combinations(V,5*m+1))


if __name__ == "__main__":
    for h in (1, 2, 3):
        check(h)
    print("OK: conflicts, fixed menus, rank and prices at first branch, tree identities")
