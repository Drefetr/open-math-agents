"""Mixed obstruction to arbitrary paid site rows. Use python -B."""
from itertools import combinations, product

from test_guard import F, GROUPS, GUARD, conflicts, independent, legal, mask, members, safe
from bare import OPPOSITE
from check import edge
from guard import cap
from mixed import output, price
from paths import path, closure
from witnesses import audit


def build(t=40):
    assert t >= 40
    g = [0]*20

    def new(n):
        base = len(g)
        g.extend([0]*n)
        return ((1 << n)-1) << base

    def join(left, right):
        assert not left & right
        for i in members(left):
            for j in members(right):
                edge(g, i, j)

    x, u, y, v, w, l, a = map(mask, range(7))
    Y, L = mask(7, 8, 9, 10), mask(11, 12, 13, 14)
    p, z, r, d, su = map(mask, range(15, 20))
    A0, aa = new(t-2), new(1)
    B0, B1, B2, bb = new(t-21), new(10), new(10), new(1)
    A, B = A0 | aa, B0 | B1 | B2 | bb
    H0, S = new(26), new(12)
    H = H0 | p
    q0, q1, q2, q3 = [new(1) for _ in range(4)]
    Q = q0 | q1 | q2 | q3
    ac = [mask(i) for i in list(members(A0))[:3]]
    blocks, fillers = [], 0
    for weight in (1, 9):
        parts = [new(weight) for _ in range(3)]
        blocks.append(parts)
        for i, part in enumerate(parts):
            f = new(weight)
            fillers |= f
            join(f, H0 | part)
            for j in range(i):
                join(part, parts[j])
            join(part, (sum(ac) ^ ac[i]) | ((q0 | q1 | q2) ^ [q2, q0, q1][i]))
    (sx, V1, _), (U2, V2, _) = blocks
    for i in range(6):
        edge(g, i, (i+1) % 6)
    join(a, 63 | sx | V1)
    join(Y, y | v | w)
    join(L, v | w | l)
    join(Y | L | d, B1 | B2 | U2 | V2)
    join(B1, U2)
    join(B2, V2)
    join(p, u | v | w)
    join(H0, v | w | A0 | Q)
    join(A, u | y)
    join(B, x | l)
    join(B0, A | su)
    join(A0 ^ sum(ac), B1 | B2 | bb)
    join(Q, x | u)
    join(Q ^ q0, y | l)
    join(q0, aa | bb)
    join(su, u | q0 | q1)
    join(sx, x)
    join(V1, w)
    join(z, p | aa | bb | su | sx | q0 | q1 | B1)
    join(r, p | B)
    join(S, H0 | a | Y | L | d | z | r)
    return g, A, B, H, Q, blocks, fillers, S


def verify(t=40):
    g, A, B, H, Q, blocks, fillers, S = build(t)
    V = (1 << len(g))-1
    D = V ^ 32767
    p, su, sx = mask(15), mask(19), blocks[0][0]
    R = D & ~(p | Q)
    C = t+50
    before, after = audit(g, V), audit(g, D)
    assert len(g) == 2*t+121 and cap(g) == C
    i = price(g, 0, 1, (mask(5), mask(2, 15)))
    j = price(g, 2, 3, (mask(1), mask(4)))
    k = price(g, 4, 5, (mask(3), mask(0)))
    assert i == mask(0, 1, 2, 5, 6, 15) | Q
    assert j == mask(1, 2, 3, 4, 6, 7, 8, 9, 10)
    assert k == mask(0, 3, 4, 5, 6, 11, 12, 13, 14)
    assert [s.bit_count() for s in (i, j, k, i | j | k, j | k)] == [10, 9, 9, 20, 15]
    assert g[0] & R == B | sx and g[1] & R == A | su
    assert g[0] & g[5] & R == B and g[1] & g[2] & R == A
    assert g[3] & g[4] & D == H and g[0] & g[1] & D == Q
    assert not g[1] & g[15] and safe(g, V, 63)
    assert all(g[b] & g[h] & D for b in members(B | sx) for h in members(H))
    assert all(not g[15] & g[i] for i in members(g[15] & D))
    q0 = Q & -Q
    for root, partner, arm, mid in ((1, 2, A, su), (0, 5, B, sx)):
        N = D & g[root]
        forced = (N & g[partner]) | (p if root == 1 else 0)
        link = [row & N if mask(i) & N else 0 for i, row in enumerate(g)]
        supp = [sum(mask(j) for j in members(row) if g[i] & g[j] & D)
                for i, row in enumerate(link)]
        assert path(link, supp, forced) == 3 and closure(link, supp, forced) is None
        start = arm & g[next(members(q0))]
        assert start.bit_count() == 1
        assert g[next(members(mid))] & Q == q0 | (q0 << 1)
        assert not (start | mid | q0 | (q0 << 1)) & ~g[16]
        assert g[partner] & Q == Q ^ q0
    print("order", len(g), "input", C, "prices 10 9 9, paths 3 3, marks", before, after)

    # Structural certificate for every final row, including partial parts.
    lists = [mask(0, 6, 7, 14), mask(0, 6, 12, 14)]
    assert all(independent(F, I) for I in lists)
    sites = lists[0] | lists[1]
    assert all(F[s] & GROUPS[1] and F[s] & GROUPS[2] for s in members(sites))
    assert sites & ~(GROUPS[0] | GROUPS[3]) == mask(0)
    assert not any(g[i] & sum(blocks[1]) for i in members(sum(blocks[0])))
    for parts in blocks:
        for part in parts:
            assert independent(g, part)
            assert all(g[i] & A and g[i] & Q for i in members(part))
        for left, right in combinations(parts, 2):
            for x in members(left):
                for y in members(right):
                    assert g[x] & mask(y)
                    assert g[x] & g[y] & A and g[x] & g[y] & Q

    traces = {}
    for pair in product(*blocks):
        E = H | B | (sum(map(sum, blocks)) ^ sum(pair))
        assert safe(g, D, E) and E.bit_count() == C-3
        assert safe(g, V, E | mask(2, 3, 5))
        traces[pair] = E
    # Touching three parts in one block gives a K4. Check every other
    # pair of patterns. Use whole parts to test independence, and only
    # guaranteed contacts to justify marks when two parts are touched.
    options = [[()] + [(b,) for b in parts] + list(combinations(parts, 2))
               for parts in blocks]
    count = 0
    for choices in product(*options):
        omit = tuple(hits[0] if hits else parts[0]
                     for hits, parts in zip(choices, blocks))
        E = traces[omit]
        possible = sum(map(sum, choices))
        assert independent(g, possible & E)
        for hits in choices:
            if len(hits) < 2:
                assert not E & sum(hits)
            else:
                assert all(g[i] & hits[0] == hits[0] for i in members(hits[1]))
        count += 1
    assert count == 49
    print("maximum exterior", C-3, "traces", len(traces), "row-0 patterns", count)

    for arm1, arm2 in product((A, A | su), (B, B | sx)):
        classes = [arm1, arm2, H, Q]
        guards = [arm2 | Q, arm1 | H | Q, 0, 0, H, 0]
        assert conflicts(g, D, range(6), guards) == (0, set())
        rows = [sum(c for c, m in zip(classes, GROUPS) if m & mask(i))
                for i in range(15)]
        assert legal(g, D, rows)
        out = output(g, D, classes, GUARD)
        assert audit(out, V) == after < before
        assert all(safe(out, V, E | I) for E in traces.values() for I in lists)
        assert cap(out) == C+1
        # A nonempty paid example. The edge between these two points
        # already has intrinsic support from the third part.
        paid = out.copy()
        for part in blocks[1][:2]:
            edge(paid, 0, next(members(part)))
        assert audit(paid, V) == after+2 < before
        assert all(safe(paid, V, traces[blocks[0][0], blocks[1][0]] | I)
                   for I in lists)
    for a, b, arm in ((A | su, B | sx, B), (B | sx, A | su, A | su)):
        E = S | fillers | Q | p | arm
        assert safe(g, D, E) and E.bit_count() == C-3
        assert safe(g, V, E | mask(2, 3, 5))
        other = output(g, D, [a, b, H ^ p, Q, p], OPPOSITE)
        assert any(safe(other, V, E | mask(*q)) for q in combinations(range(15), 4))
    print("two-spoke example marks", after+2)
    print("4 enlargements, 2 opposite traces, ordinary cap", C+1,
          "paid output lower bound", C+1)


if __name__ == "__main__":
    verify()
