"""Physical splitting and exact shattering checks. No Ramsey constants."""
from itertools import combinations, product
from random import Random

from repeated_opening import links, rank, safe
from two_tables import subsets


def forbidden(G):
    return {e for e, L in G.items() if not L} | {
        e | {v} for e, L in G.items() for v in L}


def coordinates(F, R, E):
    result = {}
    for e in E:
        if not e & R or not e-R:
            continue
        states = {e & S for S in F}
        assert e not in states
        for u, v in combinations(states, 2):
            if u | v != e or u & R == v & R:
                continue
            if not (e-R <= u or e-R <= v):
                continue
            if e-R <= u and e-R <= v:
                assert len(e & R) == 2 and len(u) == len(v) == 2
            if e-R <= v:
                u, v = v, u
            result[e, u, v] = ({S for S in F if S & e == u},
                               {S for S in F if S & e == v})
    return result


def split(F, coords, depth):
    if not depth:
        return {frozenset()}
    options = {c: (L & F, U & F) for c, (L, U) in coords.items()}
    for S, T in combinations(F, 2):
        assert any((S in L and T in U) or (T in L and S in U)
                   for L, U in options.values())
    c = max(options, key=lambda x: len(options[x][0])*len(options[x][1]))
    L, U = options[c]
    assert min(len(L), len(U))*4*len(coords) >= len(F)
    rest = {z: v for z, v in coords.items() if not z[0] & c[0]}
    left, right = (split(branch, rest, depth-1) for branch in (L, U))
    ans = left | right | {x | {c} for x in left & right}
    assert len(ans) >= 2**depth
    return ans


def direct(F, coords):
    ans = set()
    for cube in subsets(set(coords)):
        if any(i[0] & j[0] for i, j in combinations(cube, 2)):
            continue
        if all(set.intersection(F, *bits)
               for bits in product(*(coords[c] for c in cube))):
            ans.add(frozenset(cube))
    return ans


def switches():
    # Matching edges and triangles with two exact, overlapping states.
    fixed = {frozenset((0, 2)), frozenset((1, 2))}
    diamond_side = coordinates(fixed, {0, 1}, {frozenset(range(3))})
    assert len(diamond_side) == 1 and len(split(fixed, diamond_side, 1)) == 2
    R, edges, choices = set(), [], []
    for i in range(6):
        x, y, z = 3*i, 3*i+1, 3*i+2
        R.add(x)
        edges.append((x, y))
        common = set()
        if i % 2:
            common.add(z)
            edges.extend([(x, z), (y, z)])
        choices.append((common | {x}, common | {y}))
    V = set().union(*edges)
    G = links(edges, V)
    F = {frozenset().union(*word) for word in product(*choices)}
    assert all(safe(S, G) and all(not safe(S | {v}, G) for v in V-S) for S in F)
    coords = coordinates(F, R, forbidden(G))
    assert len(coords) == 6 and len(split(F, coords, 6)) == 64
    assert split(F, coords, 6) == direct(F, coords)
    # A partial coordinate can have a third trace. Do not fill in bits.
    x, y, z = 3, 4, 5
    old = next(S for S in F if x in S)
    F3 = (F-{old}) | {(old-{z}) | {y}}
    c3 = coordinates(F3, R, forbidden(G))
    assert any(len(L | U) < len(F3) for L, U in c3.values())
    assert split(F3, c3, 1) <= direct(F3, c3)
    print("mixed switches, 64 exact words, third trace checked")


def random_checks():
    rng = Random(151)
    V = set(range(8))
    count = 0
    for _ in range(150):
        edges = [e for e in combinations(V, 2) if rng.random() < .36]
        G = links(edges, V)
        if any(e <= L for L in G.values() for e in G):
            continue
        C = rank(G, V)
        tops = [frozenset(S) for S in combinations(V, C) if safe(set(S), G)]
        R = set(rng.choice(tops))
        Z = set(rng.sample(sorted(V), rng.randrange(3)))
        group = {}
        for T in tops:
            group.setdefault(T & Z, {})[T & (R-Z)] = T-Z
        for family in group.values():
            F = set(family.values())
            if len(F) < 2:
                continue
            d = C-len(next(iter(F)))
            if min(len((T ^ S) & R) for T, S in combinations(F, 2)) <= 2*d:
                continue
            coords = coordinates(F, R, [e for e in forbidden(G) if not e & Z])
            if len(coords) > 10:
                continue
            assert split(F, coords, 1) <= direct(F, coords)
            count += 1
    assert count > 30
    print("split comparisons on original graphs", count)


if __name__ == "__main__":
    switches()
    random_checks()
