"""Run python -B protected.py. No dependencies beyond the pinned controls."""
from itertools import combinations, product

from survive import (GUARD, edge, independent, mask, members, price, safe,
                     variant)


def edges(g, domain):
    for i in members(domain):
        for j in members(g[i] & domain):
            if i < j:
                yield i, j


def marks(g, domain):
    marked = set()
    for i, j in edges(g, domain):
        tips = g[i] & g[j] & domain
        if tips:
            assert independent(g, tips)
            marked.add((i, j))
    return marked


def moves(g, domain):
    """All single-component nontrivial bipartite link moves, both shores."""
    out = set()
    for v in members(domain):
        left = g[v] & domain
        while left:
            seed = left & -left
            left ^= seed
            parts = [seed, 0]
            queue = [(next(members(seed)), 0)]
            valid = True
            while queue:
                u, colour = queue.pop()
                if g[u] & parts[colour]:
                    valid = False
                add = left & g[u]
                left ^= add
                parts[1-colour] |= add
                queue.extend((w, 1-colour) for w in members(add))
            if valid and parts[1]:
                out.update((v, part) for part in parts)
    return out


def icosahedron():
    # 0 north, 1..5 upper, 6..10 lower, 11 south. Base edge 0--1.
    f = [0]*12
    for i in range(5):
        a, b = i+1, (i+1) % 5+1
        for u, v in [(0,a), (11,a+5), (a,b), (a+5,b+5), (a,a+5), (b,a+5)]:
            edge(f, u, v)
    for row in f:
        assert row.bit_count() == 5
        assert all((f[v] & row).bit_count() == 2 for v in members(row))
    assert len(marks(f, 4095)) == 30
    return f


def join(g, left, right):
    assert not left & right
    for u in members(left):
        g[u] |= right
    for v in members(right):
        g[v] |= left


def verify(ny, nl):
    g, A, B, H0, Q, blocks, su, sx = variant(21, ny, nl)
    old = (1 << len(g))-1
    D = old ^ mask(*range(15))
    H = H0 | mask(15)
    original = marks(g, D)
    ambient = marks(g, old)
    assert {(u, v) for u, v in ambient if u >= 15} == original
    classes = {}
    for v in members(D):
        classes[g[v]] = classes.get(g[v], 0) | mask(v)
    groups = list(classes.values())
    f = icosahedron()
    copies = 0
    for left, right in combinations(groups, 2):
        i, j = next(members(left)), next(members(right))
        if tuple(sorted((i, j))) not in original:
            continue
        assert all(g[u] & right == right for u in members(left))
        verts = [left, right] + [mask(len(g)+k) for k in range(10)]
        g.extend([0]*10)
        for u, v in edges(f, 4095):
            join(g, verts[u], verts[v])
        copies += 1

    # One removable common neighbour for each of the two middle edges.
    q0 = Q & -Q
    leaves = []
    for other in [su, sx]:
        v = len(g)
        g.append(0)
        join(g, mask(v), q0 | other)
        leaves.append((v, q0, other))

    aux = ((1 << len(g))-1) ^ old
    a0 = next(members(A & ~g[7]))
    assert a0 == 19
    pay = 0
    for v in members(aux):
        b = len(g)
        g.append(0)
        pay |= mask(b)
        join(g, mask(b), mask(0, 5, 17, a0, v))
        assert not g[v] & g[b]
        assert not g[b] & g[17] and not g[b] & g[a0]
    V = (1 << len(g))-1
    full = D | aux | pay
    marked = marks(g, V)
    assert {(u, v) for u, v in marked if v < old.bit_count()} == ambient
    assert {(u, v) for u, v in marked if u >= 15} == marks(g, full)
    assert g[0] & g[5] & full & ~Q == B | pay
    i = price(g, 0, 1, (mask(5), mask(2, 15)))
    j = price(g, 2, 3, (mask(1), mask(4)))
    k = price(g, 4, 5, (mask(3), mask(0)))
    assert [m.bit_count() for m in (i,j,k,i|j|k)] == [10,9,9,20]
    assert full == V & ~(j | k)
    C = 55 + aux.bit_count()
    F, (_, mb, mh, _, _), _ = GUARD
    four = mask(0, 6, 12, 14)
    assert independent(F, four) and all(F[v] & mb and F[v] & mh for v in members(four))

    count = 0
    for states in product(range(3), repeat=len(leaves)):
        edit = g.copy()
        expected = set()
        for state, (v, left, right) in zip(states, leaves):
            if state:
                row = (left, right)[state-1]
                edit[v] ^= row
                edit[next(members(row))] ^= mask(v)
            else:
                expected.update([(v, left), (v, right)])
        assert moves(edit, full) == expected
        now = marks(edit, full)
        assert {(u, v) for u, v in now if v < old.bit_count()} == original
        assert all(edit[h] & edit[b] & full for h in members(H)
                   for b in members(B | pay | sx))
        for omitted in product(*blocks):
            E = H | B | pay | (sum(map(sum, blocks)) ^ sum(omitted))
            assert E.bit_count() == C-3 and safe(edit, full, E)
            assert safe(g, V, E | mask(2,3,5))
            count += 1

    # Verify that the new pairs can instead be detached as bare edges.
    peeled = [row & old for row in g[:old.bit_count()]] + [0]*(2*aux.bit_count())
    for v, b in zip(members(aux), members(pay)):
        edge(peeled, v, b)
    assert marks(peeled, V) == ambient < marked
    print("tips", ny, nl, "copies", copies, "pairs", pay.bit_count(),
          "order", len(g), "cap", C, "guarded", C+1)
    print("states", 9, "traces", count, "ambient marks", len(marked),
          "after detaching", len(ambient))


if __name__ == "__main__":
    verify(1, 1)
    verify(4, 4)
