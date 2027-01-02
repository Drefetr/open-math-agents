"""Small direct tests for TerminalBanks. No search for Ramsey orders."""
from itertools import combinations, product

from contact_tables import add, edge, subs, triangle_free
from exterior_rows import conflicts
from heavy_wiring import graph
from remote_tips import triangles
from return_joins import induced


def row(g, D, W):
    return set.union(*(g[x] for x in D)) & W


def two_sides(g, W, A, B, paths, r, split, hub=False):
    out = induced(g, W)
    demands, full, trimmed = {}, {}, {}

    def site(D, skip=frozenset()):
        v = -1-len(demands)
        demands[v] = set(D)
        out[v] = set()
        for x in row(g, D, W)-skip:
            edge(out, v, x)
        return v

    for path in paths:
        for x, y in zip(path, path[1:]):
            site({x, y})
    for i, D in enumerate((A, B)):
        full[i] = {site(D) for _ in range(len(D)-len(paths))}
        trimmed[i] = {site(D, split[i]) for _ in range(r)}
    for x, y in product(trimmed[0], trimmed[1]):
        assert not out[x] & out[y]
        edge(out, x, y)
    labels = set.union(set(A), set(B), *map(set, paths))
    assert len(out) == len(W)+len(labels)+r-int(hub)
    return out, demands, full, trimmed


def marked():
    # One connecting path through a fifth label, two marked row contacts.
    g = graph(10, [(0, 5), (0, 6), (5, 6), (1, 7), (2, 7),
                   (1, 8), (2, 8), (3, 9), (4, 9)])
    W = set(range(5, 10))
    split = [{7}, {8}]
    out, demands, full, trimmed = two_sides(
        g, W, {0, 1}, {2, 3}, [[0, 4, 3]], 1, split)
    before, after = conflicts(g), conflicts(out)
    checks = drops = 0
    for S in subs(out):
        if any(e <= S for e in after):
            continue
        J = S-W
        drop = set().union(*(split[i] for i in range(2)
                             if J & trimmed[i] and not J & full[i]))
        returned = set().union(*(demands[x] for x in J))
        restored = (S & W)-drop | returned
        assert len(restored) >= len(S)
        assert not any(e <= restored for e in before)
        drops += len(drop & S)
        checks += 1
    assert drops
    return checks, drops


def physical(t, a):
    g = graph(1, [])
    blocks = [[{add(g) for _ in range(a)} for _ in range(2)] for _ in range(t)]
    link = [min(blocks[i][0]) for i in (0, 1)]
    edge(g, *link)
    common = []
    for A, B in blocks:
        points = [add(g) for _ in range(2*a-4)]
        common.append([set(points[:a-2]), set(points[a-2:])])
        for x in A | B:
            edge(g, 0, x)
            edge(g, x, add(g))
            for y in points:
                edge(g, x, y)
    for left, right in combinations(blocks, 2):
        for A, B in product(left, right):
            for _ in range(t):
                x, y = add(g), add(g)
                edge(g, x, y)
                for u in A:
                    edge(g, u, x)
                for u in B:
                    edge(g, u, y)
    assert triangles(g) == {frozenset([0]+link)}
    W = set(g)-{0}-g[0]
    count = 0
    for (A, B), split in zip(blocks, common):
        assert row(g, A, W) & row(g, B, W) == set.union(*split)
        paths = list(zip(sorted(A)[:2], sorted(B)[:2]))
        out, demands, full, trimmed = two_sides(g, W, A, B, paths, 1, split, True)
        assert triangle_free(out)
        for J in subs(demands)[1:]:
            if any(out[x] & J for x in J):
                continue
            U = set.union(*(demands[x] for x in J))
            lost = row(g, U, W)-row(out, J, W)
            assert len(U)-len(lost) > len(J)
            count += 1
    return len(g), count


def template():
    # Three groups, two trees. Five-cycle with repeated group indices.
    groups = [set(range(i, i+3)) for i in (0, 3, 6)]
    trees = [{0, 3}, {3, 6}, {1, 4}, {1, 7}]
    extra = [0, 1, 2, 0, 1]
    count = 0
    for F, full, T in product(subs(range(4)), subs(range(3)), subs(range(5))):
        if any((x+1) % 5 in T for x in T):
            continue
        active = full | {extra[x] for x in T}
        U = set().union(*(groups[x] for x in active), *(trees[e] for e in F))
        assert len(U)-len(active-full) >= len(F)+len(full)+len(T)
        count += 1
    return count


def crossing():
    # Pair lists on a prescribed bipartition. Check the cut argument with
    # overlapping colours at equality, and find a tree by direct extension.
    from deficit_routes import partitions
    A, B = {0, 1, 2}, {3, 4, 5}
    lists = {(x, y): {x+y, 3+(x*(y-3)) % 5} for x, y in product(A, B)}
    for U, V in product(subs(A)[1:], subs(B)[1:]):
        assert len(set.union(*(lists[e] for e in product(U, V)))) >= len(U)+len(V)-1
    cuts = 0
    for parts in partitions(A | B):
        keys = {x: i for i, part in enumerate(parts) for x in part}
        colours = set().union(*(cs for (x, y), cs in lists.items() if keys[x] != keys[y]))
        assert len(colours) >= len(parts)-1
        cuts += 1

    def grow(seen, used):
        if seen == A | B:
            return len(used) == len(seen)-1
        return any(grow(seen | set(pair), used | {c}) for pair, cs in lists.items()
                   if len(seen & set(pair)) == 1 for c in cs-used)

    assert grow({0}, set())
    return cuts


if __name__ == "__main__":
    print("crossing partitions", crossing())
    print("marked returns, losses", marked())
    print("template selections", template())
    print("input order, strict selections", [physical(*p) for p in [(2, 3), (3, 4), (4, 5)]])
