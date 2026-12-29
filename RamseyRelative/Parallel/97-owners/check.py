"""Independent finite controls for 97. Pure Python, run with assertions on."""
from functools import cache
from itertools import combinations, product

from owners import solve

if not __debug__:
    raise SystemExit("Assertions required")


def subsets(V):
    V = tuple(V)
    for k in range(len(V)+1):
        for s in combinations(V, k):
            yield frozenset(s)


def make(V, E):
    G = {u: set() for u in V}
    for u, v in E:
        assert u != v
        G[u].add(v)
        G[v].add(u)
    return G


def pairs(V):
    return combinations(sorted(V), 2)


def inside(G, V):
    return {(a, b) for a, b in pairs(V) if b in G[a]}


def triangles(G, V):
    return {s for s in combinations(sorted(V), 3) if len(inside(G, s)) == 3}


def marked(G, V):
    return {e for tri in triangles(G, V) for e in pairs(tri)}


def safe_sets(G):
    bare, tri = inside(G, G) - marked(G, G), triangles(G, G)
    return [s for s in subsets(G) if all(not s.issuperset(t) for t in bare | tri)]


# Literal 93 table. Only the first three groups are used in the small sweep.
site = make(range(16), [(i, int(c, 16)) for i, row in enumerate(
    "1489be 567cf 358aef 69bcd 7cf 9bd 8ae be cd af d f e - - -".split())
    for c in row if c != "-"])
P = range(3)
groups = [range(4 + 3*i, 7 + 3*i) for i in range(4)]
S = range(4, 13)
site_edges = inside(site, S)


def profiles():
    assert not triangles(site, site)
    for A, B in combinations(groups, 2):
        assert all(len(site[a].intersection(B)) == 1 for a in A)
        assert all(len(site[b].intersection(A)) == 1 for b in B)
    ind = [s for s in subsets(site) if all(not site[i] & s for i in s)]
    for K in subsets(range(4)):
        V = set(range(4)).union(*(groups[i] for i in K))
        assert max(len(s) for s in ind if s <= V) == 2 + len(K)
    print("93 table: 16 profiles,", len(ind), "independent sets")


def eligible(G):
    return not any(len(inside(G, sub)) == 6 for sub in combinations(G, 4)) and (
        len(inside(G, P)) < 3 and inside(G, P) <= marked(G, G))


def inputs(G, T):
    N = tuple(frozenset(G[i] & T) for i in P)
    B = tuple(frozenset(u for u in N[i] if not G[u] & G[i]) for i in P)
    return (N, B, frozenset(inside(G, P)), frozenset(inside(G, T)),
            frozenset(marked(G, T)))


@cache
def columns(can, must):
    possible = set().union(*(groups[i] for i in can))
    required = set().union(*(groups[i] for i in must))
    return [s for s in subsets(possible) if required <= s
            and all(not site[a] & s for a in s)]


def masks(T, N, B, adj, E, M):
    # Enumerate by independent sets in each column. Before computing
    # bare spokes discard literal coverage failures common to all modes.
    choices = {}
    for u in T:
        can = tuple(i for i in P if u in N[i])
        must = tuple(i for i in P if u in B[i])
        tests = [(a, b) for i, j in adj if i in can and j in can
                 for a in groups[i] for b in groups[j] if b not in site[a]]
        choices[u] = [s for s in columns(can, must)
                      if all(a in s or b in s for a, b in tests)]
    C = {}
    order = sorted(T, key=lambda u: len(choices[u]))

    def extend(k):
        if k == len(order):
            yield C
            return
        u = order[k]
        test = [(v, tuple(a for i in P if {u, v} <= N[i] for a in groups[i]),
                 tuple(sorted((u, v))) in M) for v in C if tuple(sorted((u, v))) in E]
        for cs in choices[u]:
            if all(not (fixed or cs & C[v]) or all(a in cs or a in C[v] for a in sites)
                   for v, sites, fixed in test):
                C[u] = cs
                yield from extend(k+1)
                del C[u]

    yield from extend(0)


def direct(data, C):
    N, B, adj, E, M = data
    link = [(i, u, v) for u, v in E for i in P if {u, v} <= N[i]]
    marks = set(M)
    spikes = set()
    for u, v in E:
        for a in C[u] & C[v]:
            marks.add((u, v))
            spikes.update(((a, u), (a, v)))
    for incidence in (False, True):
        hit = {u: {a for a in C[u] if incidence or (a, u) not in spikes} for u in C}
        if any(a not in hit[u] and b not in hit[u]
               for i, j in adj for u in N[i] & N[j]
               for a in groups[i] for b in groups[j] if b not in site[a]):
            continue
        failed = {(u, v) for i, u, v in link for a in groups[i]
                  if a not in hit[u] | hit[v] | (C[u] & C[v])}
        if not failed & marks:
            yield (False, incidence), (marks, spikes)
            if not failed:
                yield (True, incidence), (marks, spikes)


def audit(G, T, data):
    results = {}
    trials = 0
    for C in masks(T, *data):
        trials += 1
        for mode, (M, A) in direct(data, C):
            if mode not in results:
                results[mode] = M.copy(), A.copy()
            else:
                results[mode][0].intersection_update(M)
                results[mode][1].intersection_update(A)
    for all_links, incidence in product((False, True), repeat=2):
        mode = (all_links, incidence)
        out = solve(G, P, set(G)-set(P)-T, all_links=all_links, incidence=incidence)
        assert (out is not None) == (mode in results), (data, mode)
        if out is None:
            continue
        rows, ends, old = out
        C = {u: {a for i in P if u in rows[i] for a in groups[i]} for u in T}
        assert all(not C[u].issuperset(e) for u in T for e in site_edges)
        assert all(data[1][i] <= rows[i] <= data[0][i] for i in P)
        A = {(a, u) for i in P for u in ends[i] for a in groups[i]}
        assert dict(direct(data, C))[mode] == (old, A)
        if not incidence:
            assert results[mode] == (old, A), (data, mode, results, out)
    return trials


def sweep():
    distinct = {}
    count = 0
    for E in subsets(pairs(range(6))):
        G = make(range(6), E)
        if eligible(G):
            count += 1
            for T in ({3, 4}, {3, 4, 5}):
                data = inputs(G, T)
                distinct.setdefault((len(T), data), (G, T))
    total = sum(audit(G, T, data) for (_, data), (G, T) in distinct.items())
    print("six vertices:", count, "R,", 2*count, "instances,",
          len(distinct), "distinct inputs,", total, "row tables")


def expand(G, T, rows):
    # Rename old u as u+16, leave sites in the 93 convention.
    E = list(inside(site, range(13)))
    E += [(u+16, v+16) for u, v in inside(G, T)]
    E += [(a, u+16) for a, row in rows.items() for u in row]
    return make(list(range(13)) + [u+16 for u in T], E)


def examples():
    # Shared edge, no intrinsic support on T.
    G = make(range(5), [(3, 4)] + list(product(P, (3, 4))))
    for literal in (False, True):
        assert solve(G, P, all_links=True, incidence=literal) is None
        assert solve(G, P, incidence=literal)[1:] == ([set()]*3, set())
    # Raw majority increases marks, with no failure of local restoration.
    G = make(range(5), [(0, 3), (0, 4), (3, 4)])
    T = {3, 4}
    for rows, expected in [({4: {3}, 5: {4}, 6: T}, 3),
                           ({a: T for a in groups[0]}, 7)]:
        H = expand(G, T, rows)
        assert len(marked(H, H)) == expected
        C = {u: {a for a in rows if u in rows[a]} for u in T}
        assert (False, False) in dict(direct(inputs(G, T), C))
    # Ordinary coverage can actually violate the cap.
    G = make(range(9), [(0, 3), (0, 4), (0, 5), (3, 4), (3, 5),
                         (3, 6), (4, 6), (5, 7), (6, 8)])
    T = set(G)-set(P)
    assert max(map(len, safe_sets(G))) == 6
    H = expand(G, T, {a: {3, 5} for a in groups[0]})
    C = {u: set(groups[0]) if u in (3, 5) else set() for u in T}
    assert set(dict(direct(inputs(G, T), C))) == {(True, True), (False, True)}
    good = next(s for s in subsets(range(13)) if len(s) == 5 and not inside(site, s))
    witness = good | {19, 20, 23, 24}
    assert not triangles(H, witness) and inside(H, witness) <= marked(H, H)
    print("shared edge, 3 to 7 marks, cap breach 9 > 6+2, sites", sorted(good))


def gap():
    # Three blown-up nine-cycles. Each low is shared across two groups.
    L = {a: set() for a in S}
    V, E = set(P), []

    def fresh():
        v = len(V)
        V.add(v)
        return v

    for i, j in pairs(P):
        for a, b in product(groups[i], groups[j]):
            if b not in site[a]:
                u = fresh()
                L[a].add(u)
                L[b].add(u)
    high, special = [], {}
    for i in P:
        F = {a: (fresh(), fresh()) for a in groups[i]}
        hi = set().union(*F.values())
        high.append(hi)
        for k, a in enumerate(groups[i]):
            l, r = F[a]
            back = F[groups[i][k-1]][1]
            E.append((l, r))
            E.extend(product((back, l), L[a]))
            special[a] = L[a] | (hi - {back, l})
            E.extend((i, v) for v in L[a] | {l, r})
    for u, v in list(E):
        if u not in P:
            z = fresh()
            E.extend(((z, u), (z, v)))
    G = make(V, E)
    T = V - set(P)
    assert all(not G[x] & G[y] & G[z] for x, y, z in triangles(G, V))
    assert solve(G, P) is None

    def count(rows):
        C = {u: {a for a in S if u in rows[a]} for u in T}
        assert all(not C[u].issuperset(e) for u in T for e in site_edges)
        old, spoke = dict(direct(inputs(G, T), C))[True, True]
        H = expand(G, T, rows)
        assert len(marked(H, H)) == len(old) + len(spoke)
        return len(spoke)

    assert count(special) == 18
    assert count({a: high[i] for i in P for a in groups[i]}) == 54
    # Independent uniform search using per-group covers with cost < 6.
    # The all-high cover dominates every cover containing all six highs.
    menus = []
    for i in P:
        hi = high[i]
        menu = []
        for A in subsets(hi):
            row = set(A)
            for v in hi-A:
                row |= (G[v] & G[i])
            if row & hi != A:
                continue
            assert all(row & {u, v} for u, v in inside(G, G[i]))
            menu.append((row, 3*sum(bool(G[u] & row) for u in row)))
        menus.append(menu)
    best = min(sum(k for _, k in items) for items in product(*menus)
               if all(not a[0] & b[0] for a, b in combinations(items, 2)))
    assert best == 30
    print("literal spoke gap: 18 unequal, 30 repeated, 54 majority")


if __name__ == "__main__":
    profiles()
    examples()
    gap()
    sweep()
