"""Check the finite prescribed graph before applying separation.

Size parameters are independent here. No sampling, global cap check or solver.
"""

from itertools import combinations, product

B, COPIES, GROUP_SIZE = 2048, 3, 128
TOGGLES = ("+u0 -u0 +w0 -w0 -h0 +d0 +e0 -e0 -d0 "
           "+d1 +e1 -e1 -d1 +h1 +u1 -u1 +w1 -w1").split()
STEPS = 2 * len(TOGGLES) - 1
LENGTH = 12 * STEPS
G = []
colour = {}
BARE = 2


def vertex():
    G.append(set())
    return len(G) - 1


def fresh(n):
    return [vertex() for _ in range(n)]


def edge(x, y, s=BARE):
    assert x != y and y not in G[x]
    G[x].add(y)
    G[y].add(x)
    colour[min(x, y), max(x, y)] = s


def col(x, y):
    return colour[min(x, y), max(x, y)]


def independent(row, J):
    return all(row.isdisjoint(J[x]) for x in row)


def powerset(seq):
    for k in range(len(seq) + 1):
        for choice in combinations(seq, k):
            yield set(choice)


root, p = fresh(2)
edge(root, p)
shores = [fresh(2), fresh(2)]
pairs = list(product(*shores))
link = set().union(*shores)
centres = [[], []]
centre = {}
for side, shore in enumerate(shores):
    for a in shore:
        edge(root, a, side)
for i, j in product(range(2), repeat=2):
    a, c = shores[0][i], shores[1][j]
    s = i ^ j
    edge(a, c, 1 - s)
    r = vertex()
    centres[s].append(r)
    centre[a, c] = centre[c, a] = r
    edge(a, r, s)
    edge(c, r, s)


def selector(own, c, j):
    """Return full cuts of width two, classified by independent sign."""
    labels = {}
    by_sign = [[], []]
    for i, a in enumerate(own):
        h = centre[a, c]
        s = i ^ j
        labels[f'h{i}'] = h
        u, d, e, w = fresh(4)
        for name, x, t in zip("udew", [u, d, e, w], [1-s, s, s, 1-s]):
            labels[f'{name}{i}'] = x
            edge(c, x, t)
        for x, y, t in zip([h, u, d, e, w], [u, d, e, w, h],
                           [1-s, s, 1-s, s, 1-s]):
            edge(x, y, t)
    left = [fresh(12) for _ in range(STEPS)]
    right = [fresh(12) for _ in range(STEPS)]
    for i in range(STEPS):
        for x in left[i]:
            edge(x, own[0])
            for y in right[i] + (right[i+1] if i+1 < STEPS else []):
                edge(x, y)
        for y in right[i]:
            edge(y, own[1])
    for i, toggle in enumerate(TOGGLES):
        for x in (left if toggle[0] == '+' else right)[2*i]:
            edge(x, labels[toggle[1:]])
    # Read off the available labels from the graph rather than the toggles.
    for k in range(STEPS + 1):
        control = set().union(*(right[:k] + left[k:]))
        assert len(control) == LENGTH and independent(control, G)
        free = {x for x in labels.values() if G[x].isdisjoint(control)}
        assert len(free) <= 2
        if len(free) == 2:
            x, y = free
            assert y in G[x] and {x, y} <= G[c] and col(x, y) != BARE
            by_sign[1-col(x, y)].append(control | free)
    return by_sign


tops = {}
for side, own in enumerate(shores):
    units = [selector(own, c, j) for j, c in enumerate(shores[1-side])]
    fillers = fresh(B - 2*LENGTH - 4)
    for i, q in enumerate(fillers):
        edge(q, own[i % 2])
    for s in range(2):
        tops[side, s] = [set(fillers) | I | J for I, J in
                         product(units[0][s], units[1][s])]

lower, paths = {}, {}
for s in range(2):
    labels = fresh(B-4)
    for i, r in enumerate(centres[s]):
        for x in labels[10*i:10*i+10]:
            edge(x, r)
    lower[s] = set(labels + centres[1-s])
    size = GROUP_SIZE
    groups = [labels[k:k+size] for k in range(0, len(labels), size)]
    groups += [[r] for r in centres[1-s]]
    for group in groups:
        for a, c in pairs:
            family = []
            for _ in range(COPIES):
                path = fresh(4)
                family.append(path)
                for x, y in zip(path, path[1:]):
                    edge(x, y)
                for i, w in enumerate([a, c, a, c]):
                    endpoint = i in (0, 3)
                    t = s if endpoint and w in G[group[0]] else BARE
                    edge(path[i], w, t)
                    if endpoint:
                        for q in group:
                            edge(q, path[i], t)
            for q in group:
                paths[s, q, a, c] = paths[s, q, c, a] = family

P = set(range(len(G))) - link - {root, p}
triangles = 0
for (x, y), t in colour.items():
    common = G[x] & G[y]
    assert bool(common) == (t != BARE)
    assert independent(common, G)  # K4 test
    for z in common:
        assert {t, col(x, z), col(y, z)} == {0, 1}
        triangles += (y < z)
for a, c in pairs:
    assert G[a] & G[c] & P == {centre[a, c]}
print(f"prescribed vertices={len(G)} edges={len(colour)} triangles={triangles}")
print(f"selector units=4 full cuts={4*(STEPS+1)} length={LENGTH}")

site_edges = "xy yz xv zv yt uv vw wt tu".split()
sites = [I for I in powerset("xyzuvwt") if not any(set(e) <= I for e in site_edges)]
assert [sum(len(I) == k for I in sites) for k in range(8)] == [1, 7, 12, 6, 1, 0, 0, 0]
canonical = {}
num_projections = num_outside = cycles = checks = directions = losses = 0
for s in range(2):
    H = [{y for y in nbr if col(x, y) in (s, BARE)} for x, nbr in enumerate(G)]
    all_tops = tops[0, s] + tops[1, s]
    assert all(len(I) == B and independent(I, H) for I in all_tops)
    S = lower[s]
    assert len(S) == B-2 and independent(S, G)
    assert all(H[w] & lower[1-s] for w in link)
    for q in S:
        # Each cross pair charges separate labels at this same q.
        vertices = [x for a, c in pairs for path in paths[s, q, a, c] for x in path]
        assert len(set(vertices)) == len(vertices) == 16*COPIES
    assert all(H[w].isdisjoint(S) for w in link)
    for side, own in enumerate(shores):
        bank = (H[own[0]] | H[own[1]]) & P
        projections = {frozenset(I-bank) for I in tops[side, s]}
        assert len(projections) == 9
        num_projections += len(projections)
        relevant = set().union(*projections)
        for subset in powerset(relevant):
            num_outside += 1
            assert not independent(subset, H) or any(subset.isdisjoint(I) for I in projections)
        for i in range(2):
            a, ap = own[i], own[1-i]
            c, cp = shores[1-side][i ^ s], shores[1-side][1 ^ i ^ s]
            A, Ap, D, Dp = [H[w] & P for w in (a, ap, c, cp)]
            h, g = centre[a, c], centre[ap, c]
            assert A & D == {h} and g in S
            Y = D - {h}
            V = {x for x in G[c] & G[h] & P if col(c, x) == col(h, x) == 1-s}
            assert all(I & (Y | V) for I in all_tops)
            assert g not in V | Ap
            assert len(Y | V) <= B-3 and A.isdisjoint(Ap) and D.isdisjoint(Dp)
            for I in all_tops:
                if not I & Y:
                    assert h in I and any(col(h, x) == 1-s for x in I & V)
                    losses += 1
            for q in S:
                used = set()
                for path in paths[s, q, a, c]:
                    assert set(path) <= A | D and used.isdisjoint(path)
                    used.update(path)
                    walk = [q] + path + [q]
                    assert all(y in H[x] for x, y in zip(walk, walk[1:]))
                    cycles += 1
            removed = D & H[g]
            assert len(removed) == 2*COPIES + 2 and h not in removed
            assert all(col(x, g) == col(x, c) == s for x in removed)
            assert all(x in H[c] and x not in H[cp] for x in removed)
            canonical[s, c] = (h, g, V, removed)
            for relaxed, edit in product((False, True), repeat=2):
                W = (D-removed) | {g} if relaxed else D
                if edit:
                    values = [A-{h}, D, Ap, A, set(), W, Dp]
                else:
                    values = [A, Y, Ap, A, V, W, Ap]
                rows = dict(zip("xyzuvwt", values))
                assert all(independent(R, H) for R in rows.values())
                assert all(rows[x].isdisjoint(rows[y]) for x, y in site_edges)
                for I in sites:
                    blocked = set().union(*(rows[x] for x in I))
                    # All displayed tops and their subsets, and both lower classes.
                    for Q in all_tops + list(lower.values()):
                        ok = len(I) + len(Q - blocked) <= B+1
                        assert ok == (relaxed or I != set("xzuw") or Q != S)
                        checks += 1
            directions += 1
for (s, c), (h, g, V, removed) in canonical.items():
    assert canonical[1-s, c] == (g, h, removed, V)
print(f"projections={num_projections} candidate subsets={num_outside} independent covers=0")
print(f"directed pairs={directions} private top incidences={losses} cycle checks={cycles}")
print(f"opposite-centre payments={directions} contacts removed per payment={2*COPIES+2}")
print(f"site sets={len(sites)} occupation checks on displayed sets={checks}")
