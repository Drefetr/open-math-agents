"""Certificate for a strict rise under every independent-row augmentation."""
from itertools import combinations, product

from test_guard import F, GROUPS, GUARD, conflicts, independent, legal, mask, members, safe
from bare import OPPOSITE
from check import edge, subsets
from mixed import output, price
from paths import closure, path
from witnesses import audit


def build(t=5, weights=(7, 6)):
    assert t >= 5 and len(weights) == 2 and min(weights) >= 1 and sum(weights) >= 13
    g = [0]*21

    def new(n):
        start = len(g)
        g.extend([0]*n)
        return ((1 << n)-1) << start

    def join(L, R):
        assert not L & R
        for i in members(L):
            for j in members(R):
                edge(g, i, j)

    x, u, y, v, w, l, a = map(mask, range(7))
    Y, L = mask(*range(7, 11)), mask(*range(11, 15))
    p, z, r, d, su, sx = map(mask, range(15, 21))
    A0, aa, B0, bb, H0 = [new(n) for n in (t-2, 1, t-1, 1, 4)]
    A, B, H = A0 | aa, B0 | bb, H0 | p
    q0, q1, q2, q3 = [new(1) for _ in range(4)]
    Qp = q1 | q2 | q3
    Q = Qp | q0
    for i in range(6):
        edge(g, i, (i+1) % 6)
    join(a, 63)
    join(Y, y | v | w)
    join(L, v | w | l)
    join(p, u | v | w)
    join(A, u | y)
    join(B, x | l)
    join(H0, v | w)
    join(Q, x | u)
    join(Qp, y | l)
    join(A0, B | H0)
    join(B0, aa | su)
    join(H0, Q)
    join(q0, aa | bb)
    join(su, u | q0 | q1)
    join(sx, x | q0 | q1)
    join(z, p | aa | bb | su | sx | q0 | q1)
    join(r, p | B0)
    join(d, A0 | Qp)
    common = a | Y | L | r | d
    colours = list(map(mask, list(members(A0))[:3]))
    qs = [q1, q2, q3]
    prisms = []
    for weight, special in zip(weights, (z, sx)):
        parts = [[new(weight) for _ in range(5)] for _ in range(3)]
        prisms.append(parts)
        for j in range(5):
            col = [0, 1, 0, 1, 2][j]
            for h in range(3):
                part = parts[h][j]
                c = (col + int(h == 1)) % 3
                join(part, colours[c] | qs[c])
                for k in range(h):
                    join(part, parts[k][j])
                if h < 2:
                    join(part, parts[h][(j+1) % 5] | common | special)

    return g, A, B, H, Q, prisms


def verify(t=5, weights=(7, 6)):
    g, A, B, H, Q, prisms = build(t, weights)
    x, u, y, v, w, l, a = map(mask, range(7))
    Y, L = mask(*range(7, 11)), mask(*range(11, 15))
    p, z, r, d, su, sx = map(mask, range(15, 21))
    common = a | Y | L | r | d
    core = (1 << (len(g)-15*sum(weights)))-1
    H0 = H ^ p
    q0 = Q & -Q
    q1 = q0 << 1
    aa, bb = g[next(members(q0))] & A, g[next(members(q0))] & B
    assert aa.bit_count() == bb.bit_count() == 1
    V = (1 << len(g))-1
    D = V ^ 32767
    R = D & ~(p | Q)
    C = t+8+10*sum(weights)
    before = audit(g, V)
    assert safe(g, V, 63) and not g[1] & g[15]
    assert price(g, 0, 1, (l, y | p)) == x | u | a | y | l | p | Q
    assert price(g, 2, 3, (u, w)) == y | v | a | u | w | Y
    assert price(g, 4, 5, (v, x)) == w | l | a | v | x | L
    assert g[0] & g[1] & D == Q and g[3] & g[4] & D == H
    assert g[1] & R == A | su and g[0] & R == B | sx
    assert g[1] & g[2] & R == A and g[0] & g[5] & R == B
    assert all(g[b] & g[h] & D for b in members(B | sx) for h in members(H))
    assert all(not g[15] & g[i] for i in members(g[15] & D))
    for root, mate, start, mid in [(1, 2, aa, su), (0, 5, bb, sx)]:
        N = g[root] & D
        forced = (N & g[mate]) | (p if root == 1 else 0)
        link = [row & N if mask(i) & N else 0 for i, row in enumerate(g)]
        supp = [sum(mask(j) for j in members(row) if g[i] & g[j] & D)
                for i, row in enumerate(link)]
        assert path(link, supp, forced) == 3 and closure(link, supp, forced) is None
        assert not (start | q0 | mid | q1) & ~g[16]
    print("order", len(g), "prices 10 9 9, paths 3 3, marks", before, audit(g, D))
    # Independent upper bound. Ignore all interactions of the ordinary
    # core with the blocks. Keep ambient marks while searching the core.
    ordinary = core & ~(common | z | sx)
    best = 0

    def search(remaining, chosen):
        nonlocal best
        if chosen.bit_count()+remaining.bit_count() <= best:
            return
        if not remaining:
            best = chosen.bit_count()
            return
        bit = remaining & -remaining
        i = bit.bit_length()-1
        if all(g[i] & g[j] and not g[i] & g[j] & chosen
               for j in members(g[i] & chosen)):
            search(remaining ^ bit, chosen | bit)
        search(remaining ^ bit, chosen)

    search(ordinary, 0)
    assert best == t+8
    fixed = p | B | H0
    bases = [fixed, p | Q | B, p | Q | A | su]
    endpoints = 0
    assert len(g) == 28+2*t+15*sum(weights)
    for parts, weight, extra in zip(prisms, weights, (z, sx)):
        flat = sum(parts, [])
        reps = [next(members(part)) for part in flat]
        assert all(part.bit_count() == weight and all(g[i] == g[j] for i in members(part))
                   for j, part in zip(reps, flat))
        all_parts = sum(flat)
        assert all(g[i] & all_parts == sum(flat[:10]) for i in members(common | extra))
        assert all(g[i] & A and g[i] & Q and not g[i] & fixed
                   for i in members(all_parts))
        endpoints |= sum(flat[:10])
        # The bound with any top requires the first ten hits independent.
        high = low = 0
        ends = mask(*reps[:10])
        for hits in subsets(mask(*reps)):
            if safe(g, V, hits):
                high = max(high, hits.bit_count())
                if independent(g, hits & ends):
                    low = max(low, hits.bit_count())
        assert (high, low) == (10, 9)
        cols = list(zip(*parts))
        for col in cols:
            for b, c in combinations(col, 2):
                assert all(g[i] & c == c for i in members(b))

        # Check every local omission, including those with no possible
        # independent row. Representatives suffice by identical rows.
        for omitted in product(*cols):
            chosen = all_parts ^ sum(omitted)
            assert chosen.bit_count() == 10*weight
            assert safe(g, D, fixed | (chosen & mask(*reps)))
        assert not any(g[i] & (V ^ core ^ all_parts) for i in members(all_parts))
    for selected in subsets(common | z | sx):
        loss = sum(wt for wt, special in zip(weights, (z, sx))
                   if selected & (common | special))
        assert loss >= selected.bit_count()
    for base in bases:
        E = base | endpoints
        assert safe(g, D, E) and E.bit_count() == C-3
        assert safe(g, V, E | y | l | v)
    print("ordinary maximum", best, "block maxima 10/9 times", weights,
          "host cap", C, "trace sizes", [b.bit_count()+endpoints.bit_count() for b in bases])

    exceptional = (mask(0, 6, 7, 14), mask(0, 6, 12, 14))
    # For any legal rows only site 0 can see the blocks in either list.
    # Its intersections within each column must lie in a single part.
    for sites in exceptional:
        assert independent(F, sites)
        assert all(F[i] & GROUPS[1] and F[i] & GROUPS[2] for i in members(sites))
        assert sites & ~(GROUPS[0] | GROUPS[3]) == mask(0)
    # Check the site profile independently. A candidate list of size k
    # must have k-1 returnable roots, using only the groups it meets.
    lists = [I for I in subsets(32767) if independent(F, I)]
    for arm1, arm2 in product((A, A | su), (B, B | sx)):
        classes = [arm1, arm2, H, Q]
        guards = [arm2 | Q, arm1 | H | Q, 0, 0, H, 0]
        assert conflicts(g, D, range(6), guards) == (0, set())
        rows = [sum(c for c, m in zip(classes, GROUPS) if m & mask(i))
                for i in range(15)]
        assert legal(g, D, rows)
        for I in lists:
            missed = 0
            for i in members(I):
                missed |= rows[i]
            assert I.bit_count() <= 1+sum(not guard & ~missed for guard in guards)
        out = output(g, D, classes, GUARD)
        for sites in exceptional:
            assert safe(out, V, fixed | endpoints | sites)
        assert audit(out, V) == audit(g, D) < before
    for a1, b1, base in [(A | su, B | sx, bases[1]), (B | sx, A | su, bases[2])]:
        opposite = output(g, D, [a1, b1, H0, Q, p], OPPOSITE)
        assert any(safe(opposite, V, base | endpoints | mask(*I))
                   for I in combinations(range(15), 4))
    print("local omissions 243 x 243, enlargements 4, site lists", len(lists),
          "universal output cap", C+1)


if __name__ == "__main__":
    verify()
