"""Run python -B matching.py from this directory. Weighted independent twins."""
from itertools import combinations, product

from protected import (GUARD, edges, icosahedron, independent, join, marks,
                       mask, members, moves, price, safe, variant)

from guard import cap

ROOT = 63
CROSS = [5, 2, 1, 4, 3, 0]
ORD = range(1, 10)
SUBSETS = [mask(*s) for s in combinations(range(11), 4)]


def cost_check():
    # Twice the expected loss charged to tips and roots, times three.
    equal = []
    for sizes in product(range(4), repeat=3):
        for roots in range(64):
            lhs = 0
            for v in range(6):
                hit = bool(roots & mask(v, CROSS[v]))
                lhs += sizes[v//2] * (1+hit)
            rhs = 3*(sum(sizes)+roots.bit_count())
            assert lhs <= rhs
            if lhs == rhs and rhs:
                assert sizes == (3,3,3) and roots.bit_count() == 3
                assert all(roots & mask(v, CROSS[v]) for v in range(6))
                equal.append(roots)
    assert len(equal) == 8
    print("loss profiles", 64*64, "nonempty equality cases", len(equal))


def check(h=2):
    g, A, B, H0, Q, blocks, su, sx = variant(21, 1, 1)
    q0, q1, q2, q3 = members(Q)
    for q in [q2, q3]:
        for i in (2, 5):
            g[i] ^= mask(q)
            g[q] ^= mask(i)
    old = (1 << len(g))-1
    D0 = old ^ 32767
    H = H0 | mask(15)
    assert cap(g) == 55
    initial = marks(g, old)
    inner = marks(g, D0)
    groups = {}
    for v in members(D0):
        groups[g[v]] = groups.get(g[v], 0) | mask(v)
    f = icosahedron()
    copies = 0
    for l, r in combinations(groups.values(), 2):
        if tuple(sorted((next(members(l)), next(members(r))))) not in inner:
            continue
        parts = [l, r] + [mask(len(g)+i) for i in range(10)]
        g.extend([0]*10)
        for i, j in edges(f, 4095):
            join(g, parts[i], parts[j])
        copies += 1
    assert copies == 42

    def point(row):
        i = len(g)
        g.append(0)
        join(g, mask(i), row)
        return i

    leaves = [point(mask(q0) | (su if i%2 == 0 else sx)) for i in range(h)]
    pools = [(q0,q2,q3), (8,9,10), (12,13,14)]
    neutral = sum(mask(*t) for t in pools)
    use = {v: 0 for v in range(6, len(g))}
    use.update({v: 1 for v in range(6, old.bit_count())})
    z, witness, blocker, chosen = {}, {}, {}, {}
    for j in ORD:
        blocker[j] = point(mask(6))
        use[blocker[j]] = mask(j)
        for v in range(6):
            t = pools[v//2][(j-1+v%2)%3]
            chosen[j,v] = t
            use[t] |= mask(j)
            a = point(mask(v,CROSS[v],t))
            z[j,v] = a
            use[a] = mask(j)
            witness[j,v] = point(mask(a,t))
            use[witness[j,v]] = 0
            if v in (0, 1):
                # Protect the new exterior triangle on a face (0,1,2).
                ids = [t, a, witness[j,v]] + list(range(len(g), len(g)+9))
                g.extend([0]*9)
                for b in ids[3:]:
                    use[b] = 0
                for l, r in edges(f, 4095):
                    join(g, mask(ids[l]), mask(ids[r]))
    assert all((use[v]^1).bit_count() == 6 for v in members(neutral))

    # Assign a distinct vertex of the requested type to each inhibition.
    demand = {s: [] for s in SUBSETS}
    for v, allowed in use.items():
        for j in range(11):
            if allowed & mask(j):
                continue
            s = next(s for s in SUBSETS if s & mask(10) and s & mask(j)
                     and not s & allowed)
            if v not in demand[s]:
                demand[s].append(v)

    W = 1000+h
    weight = {s: W for s in SUBSETS}
    for i in range(9):
        weight[mask(*(1+(i+j)%9 for j in range(4)))] += 10
    for i in range(5):
        weight[mask(*(1+(4*i+j)%10 for j in range(4)))] += 1
    star = [0]*11
    sizes = [1]*len(g)
    types = {}
    for s in SUBSETS:
        assert len(demand[s]) < W
        types[s] = 0
        for v in demand[s]+[None]:
            row = 0 if v is None else mask(v)
            if s & 1:
                row |= mask(3,4) if v is not None and g[v] & mask(0,5) else mask(0,5)
            i = point(row)
            sizes.append(1 if v is not None else weight[s]-len(demand[s]))
            types[s] |= mask(i)
            for j in members(s):
                star[j] |= mask(i)
    for s, t in combinations(SUBSETS, 2):
        if not s & t:
            join(g, types[s], types[t])
    special = star[0]
    relay = point(special | B | H | sx)
    sizes.append(1)
    V = (1 << len(g))-1
    D = V ^ 32767
    def size(row):
        return sum(sizes[v] for v in members(row))

    outside = V ^ sum(types.values())
    assert size(outside) == 805+h < W-95
    C = size(special)+55
    assert C == 120*W+55 and size(V) == 330*W+95+805+h
    assert size(star[10]) == 120*W+2
    for j in range(11):
        assert independent(g, star[j])
        for v, allowed in use.items():
            # The prescribed contacts on nonroots must be exactly bare.
            contacts = g[v] & star[j]
            assert bool(contacts) != bool(allowed & mask(j))
            assert all(not g[v] & g[u] for u in members(contacts))
        assert g[relay] & star[j] and independent(g, g[relay])
    marked = marks(g, V)
    assert {(a,b) for a,b in marked if b < old.bit_count()} == initial
    assert all(not (s & t) and not g[a] & g[b]
               for s,t in combinations(SUBSETS,2) if not s & t
               for a in members(types[s]) for b in members(types[t]))
    i = price(g, 0, 1, (mask(5), mask(2, 15)))
    j = price(g, 2, 3, (mask(1), mask(4)))
    k = price(g, 4, 5, (mask(3), mask(0)))
    assert [size(r) for r in [i,j,k,i|j|k]] == [10,9,9,20]
    assert V ^ (j | k) == D and i & D == Q | mask(15)
    assert g[3] & g[4] & Q == 0 and not g[1] & g[15]
    assert g[3] & g[4] & g[2] == mask(6,7)
    assert g[3] & g[4] & g[5] == mask(6,11)
    assert not special & ~((g[3] & g[4]) | (g[0] & g[5]))
    for arm, middle, root, partner in [(A,su,1,2), (B,sx,0,5)]:
        start = arm & g[q0]
        path = start | mask(q0,q1) | middle
        assert start.bit_count() == 5 and not path & ~(D0 & g[root] & g[16])
        assert g[partner] & path == start | mask(q1) and middle & g[q0] & g[q1]
    allowed_moves = moves(g,D)
    assert allowed_moves == {(v, row) for i,v in enumerate(leaves)
                             for row in (mask(q0), su if i%2 == 0 else sx)}
    F, (ma, mb, mh, mq, _), _ = GUARD
    four = mask(0,6,12,14)
    assert independent(F,four) and four & ~(ma | mq) == mask(0)
    assert all(F[v] & mb and F[v] & mh for v in members(four))
    for block in blocks:
        for part in block:
            for v in members(part):
                assert g[v] & A and g[v] & Q
                assert not (sum(block) ^ part) & ~g[v]
    count = 0
    for omitted in product(*blocks):
        E = special | B | H | (sum(map(sum,blocks)) ^ sum(omitted))
        assert size(E) == C-3 and safe(g,D,E)
        assert safe(g,V,E | mask(2,3,5))
        assert safe(g,D & ~neutral,E)
        count += 1

    # Every subset of one alternating shore can replace the corresponding
    # missing tips. Check the surviving supports used in the loss proof.
    for j in ORD:
        common = star[j] | mask(blocker[j], *(z[j,v] for v in range(6)))
        assert size(common) == C-6
        for shore in [(0,2,4),(1,3,5)]:
            for flags in range(8):
                roots = mask(*(v for i,v in enumerate(shore) if flags >> i & 1))
                tips = mask(*(chosen[j,v] for v in members(ROOT ^ roots)))
                M = common | roots | tips
                assert size(M) == C and safe(g,V,M)
                for a,b in edges(g,M):
                    if a < 6:
                        if tips & mask(b):
                            support = [z[d,a] for d in ORD if chosen[d,a] == b]
                            assert len(support) == 3 and not mask(*support) & ~(g[a] & g[b])
                        else:
                            assert g[b] & mask(CROSS[a])
                    else:
                        v = next(v for v in range(6) if z[j,v] == b)
                        assert a == chosen[j,v] and g[a] & g[b] & mask(witness[j,v])
    print("seed cap", 55, "copies", copies+18, "order", size(V), "cap", C,
          "guarded", C+1)
    print("types", len(types), "outside", size(outside), "traces", count,
          "replacement checks", 9*2*8)


if __name__ == "__main__":
    cost_check()
    check()
