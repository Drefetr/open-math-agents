"""Checks for DisjointDisagreements.md. Run with assertions enabled."""
from itertools import combinations
from cut_rewiring import edge, conflicts, powers


def search(rows, links, reverse=False):
    owners = set().union(*(y for y, _ in rows))
    base = set().union(*(b for _, b in rows))
    r = max(len(y) for y, _ in rows)
    common = {y: set.intersection(*(b for t, b in rows if y in t)) for y in owners}
    mate = {}

    def augment(y, seen):
        for v in sorted(common[y]-seen, reverse=reverse):
            if v in seen:
                continue
            seen.add(v)
            if v not in mate or augment(mate[v], seen):
                mate[v] = y
                return True
        return False

    for y in sorted(owners, reverse=reverse):
        augment(y, set())
    roots = owners-set(mate.values())

    def walk(y, points, out, allowed, group):
        if len(points) == r:
            return
        missed = [e for e in links[y] if not e & points]
        if not missed:
            return
        pair = min(missed, key=sorted)
        assert pair & allowed
        for a in pair & allowed:
            out.append(a)
            walk(y, points | {a}, out, allowed, group)
            if a in mate and mate[a] in group:
                walk(mate[a], points | {a}, out, allowed, group)

    all_out = []
    for y in roots:
        walk(y, set(), all_out, set().union(*(e for row in links.values() for e in row)), owners)
    assert base-set(mate) <= set(all_out)
    assert len(all_out) <= len(roots)*2*(4**r-1)//3
    for group, allowed in rows:
        local = []
        for y in roots & group:
            walk(y, set(), local, allowed, group)
        assert {a for a in allowed if mate.get(a) not in group} <= set(local)
    return len(roots)


def tree(d):
    # Heap indices, with root 1. Separate ranges for points and owners.
    n = 2**d
    levels = set(range(3*n, 3*n+2*d))
    base = set(range(2, 2*n)) | set(range(2*n+2, 3*n)) | levels
    nodes = set(range(1, n))
    extra = set(range(n, n+d))
    owners = {-i for i in nodes | extra}
    g = set()

    def star(x, neighbours):
        g.update(edge(x, y) for y in neighbours)

    for i in range(d):
        f = 3*n+2*i
        g.add(edge(f, f+1))
        star(-n-i, [f, f+1])
        for w in range(2**i, 2**(i+1)):
            star(-w, [f, f+1, 2*w, 2*w+1])
            for j in (0, 1):
                g.add(edge(f+j, 2*w+j))
            if w > 1:
                star(-w, [w, 2*n+w])
                g.add(edge(w, 2*n+w))
    bad = conflicts(base | owners, g)
    assert all(len(e) == 3 and len(e & base) == 2 for e in bad)
    links = {y: {e-{y} for e in bad if y in e} for y in owners}
    assert all(len(links[-w]) == 3+(w > 1) for w in nodes)
    assert all(len(links[-w]) == 1 for w in extra)
    rows = []
    for leaf in range(n, 2*n):
        path = [leaf >> i for i in range(d, -1, -1)]
        group = {-w for w in path[:-1]} | {-i for i in extra}
        cover = set(path[1:]) | {3*n+2*i+1-w%2 for i, w in enumerate(path[1:])}
        assert len(group) == len(cover) == 2*d
        assert all(e & cover for y in group for e in links[y])
        rows.append((group, cover))
    assert len(set.union(*(b for _, b in rows)))-len(owners) == n-1+d
    for (y, b), (z, c) in combinations(rows, 2):
        assert all(e & levels for t in y & z for e in links[t] if not e & (b & c))
    if d <= 2:
        # Check all base omissions by counting insertible owners.
        for p in powers(base):
            assert sum(all(e & p for e in links[y]) for y in owners) <= len(p)
    for reverse in (False, True):
        assert search(rows, links, reverse) == d+1
    candidates = {-2*n-i for i in range(n//2)}
    for w in range(n, 2*n):
        q = 5*n+w
        base.add(q)
        g.add(edge(w, q))
        star(-2*n-(w-n)//2, [w, q])
    bad = conflicts(base | owners | candidates, g)
    assert all(len(e) == 3 and len(e & base) == 2 for e in bad)
    assert all({e-{y} for e in bad if y in e} == links[y] for y in owners)
    pairs = {x: {e-{x} for e in bad if x in e} for x in candidates}
    assert all(len(edges) == 2 for edges in pairs.values())
    assert len(set().union(*(e for row in pairs.values() for e in row))) == 2*n
    if d <= 2:
        for cover in powers(base):
            selected = {y for y in owners if all(e & cover for e in links[y])}
            entered = sum(all(e & cover for e in pairs[x]) for x in candidates)
            assert len(selected)+entered <= len(cover)
            if len(selected) == len(cover) <= 2*d and cover & set(range(n, 2*n)):
                assert (selected, cover) in rows


if __name__ == '__main__':
    for depth in range(1, 5):
        tree(depth)
    # Separate choices for the first and third owners, with a common middle.
    rows = [({0, 1}, {0, 2}), ({0, 1}, {1, 2}),
            ({1, 2}, {2, 4}), ({1, 2}, {2, 5})]
    links = {i: {edge(2*i, 2*i+1)} for i in range(3)}
    for order in (False, True):
        assert search(rows, links, order) == 2
    print("Tree links, full Hall controls and local output searches passed")
