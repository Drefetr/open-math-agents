"""Check the triple move and a simultaneous local obstruction. Python 3.10+."""
from itertools import combinations, permutations, product
from functools import lru_cache
from trace_window import BASE, bits


def masks(table):
    edges = [bits(pair) for pair in BASE[table].split()]
    return [m for m in range(1 << 15) if all(m & e != e for e in edges)]


def check_move():
    # Exterior incidence bits a,u,v. A particular 111 point changes sites.
    patterns = [(p, False) for p in range(1, 8)] + [(7, True)]
    possible = []
    for p, moved in patterns:
        a, u, v = [bool(p & k) for k in (1, 2, 4)]
        hit = [a, a and not moved, a, u and not a, u, (v and not a) or moved, v]
        mask = sum(1 << j for j, yes in enumerate(hit, 8) if yes)
        assert all(mask & bits(e) != bits(e) for e in BASE["123"].split())
        possible.append((p, mask))
    exceptions = set()
    for m in masks("123"):
        missed = 7
        for p, mask in possible:
            if not mask & m:
                missed &= ~p
        for w, x in product(range(2), repeat=2):
            if (w and m & 0xA7) or (x and m & 0x27):
                continue
            d = sum(bool(m & k) for k in (7, 56, 192))
            # Can restore all available digits, or all available D points,
            # or digit 3 with x. No appeal to a host-specific top.
            restore = max(d, w+x+missed.bit_count(), x+bool(m & 192))
            if m.bit_count()+w+x > 2+restore:
                assert m.bit_count()+w+x == 3+restore
                exceptions.add((f"{m:04X}", w, x))
    print("triple move exceptions", sorted(exceptions))
    assert exceptions == {("0A08", 0, 1), ("0A08", 1, 0), ("0A08", 1, 1),
                          ("0A88", 0, 1), ("2050", 1, 1)}


S, T, B = range(4), range(4, 8), range(8, 12)
digits = (28, 29, 30)
x, z = 31, 32
# 33..37 is a pentagon.
N = 38
def host():
    g = [0] * N
    def edge(a, b):
        g[a] |= 1 << b
        g[b] |= 1 << a
    def pentagon(o):
        for i in range(5):
            edge(o+i, o+(i+1)%5)
    for i in S:
        for j in S:
            if i != j:
                edge(i, 4+j)
        edge(i, 8+i)
        for j in digits:
            edge(i, j)
        for k in range(3):
            edge(4+i, 12+2*k+int(i == k+1))
        edge(8+i, 18+i)
        edge(8+i, 23+(i+2)%4)
        edge(4+i, z)
    for k in range(3):
        edge(12+2*k, 13+2*k)
    for o in (18, 23, 33):
        pentagon(o)
    edge(x, z)
    for i, j in enumerate(digits):
        if i < 2:
            edge(j, x)
        edge(j, 35+i)
    return g


def mask(vertices):
    return sum(1 << i for i in vertices)


def members(s):
    while s:
        bit = s & -s
        yield bit.bit_length()-1
        s ^= bit


def alpha(g):
    @lru_cache(None)
    def solve(s):
        if not s:
            return 0
        i = max(members(s), key=lambda j: (g[j] & s).bit_count())
        r = s ^ (1 << i)
        return max(solve(r), 1 + solve(r & ~g[i]))
    return solve


def controls():
    g = host()
    def independent(s):
        return all(not g[i] & s for i in members(s))
    assert all(independent(g[i]) and not (g[i] >> i & 1) for i in range(N))
    allv = (1 << N)-1
    D = mask(S) | (1 << x)
    F = allv ^ D ^ mask(digits)
    assert g[28] & g[29] == D
    assert g[28] & g[30] == g[29] & g[30] == mask(S)
    assert [i for i in members(F & ~g[x]) if (g[i] & mask(S)).bit_count() >= 2] == list(T)
    solve = alpha(g)
    q = solve(allv)
    print("order, cap", N, q)
    assert q == 14
    neutral = F & ~g[x]
    for i in S:
        neutral &= ~g[i]
    assert solve(neutral) == q-5
    @lru_cache(None)
    def pick(s):
        if s == 0:
            return 0
        i = next(members(s))
        r = s ^ (1 << i)
        if solve(r) == solve(s):
            return pick(r)
        return (1 << i) | pick(r & ~g[i])

    cells = {}
    for d in digits[:2]:
        for w in S:
            for pair in combinations(S, 2):
                h = mask([d, 30, 4+w, 8+pair[0], 8+pair[1]])
                r = neutral
                for i in members(h):
                    r &= ~g[i]
                p = pick(r)
                assert p.bit_count() == q-5 and independent(p | h)
                L = mask(digits) | mask(T) | mask(B)
                assert mask(i for i in members(L) if not g[i] & p) == h
                cells[d, w, pair] = p | (h & ~mask(digits))
    assert len(set(cells.values())) == len(cells)
    print("simultaneous cells", len(cells))
    total = 0
    for a, u, v, w in permutations(S):
        for d in digits[:2]:
            other = 57-d
            for moved, other_move in product((False, True), repeat=2):
                pair = tuple(sorted((v,w) if moved else (a,u)))
                e = cells[d,w,pair]
                old = e | mask([x] if moved else [w,x])
                rows = [g[i] & F for i in [other]*3+[d]*3+[30]*2+[a]*3+[u]*2+[v]*2]
                rows[11] &= ~g[a]
                rows[13] &= ~g[a]
                if moved:
                    rows[9] &= ~(1 << (4+w))
                    rows[13] |= 1 << (4+w)
                assert rows[9] & g[v] | (1 << (4+w) if moved else 0) == mask([4+w,4+u])
                if other_move:
                    rows[9] &= ~(1 << (4+u))
                    rows[13] |= 1 << (4+u)
                assert all(not rows[int(l,16)] & rows[int(r,16)]
                           for l,r in BASE["123"].split())
                assert all(independent(row) for row in rows)
                m = 0x0A88 if moved else 0x2050
                assert m in base_masks
                assert not m & 0x27 and (moved or not m & 0xA7)
                assert independent(old) and all(not rows[i] & e for i in members(m))
                assert old.bit_count()+m.bit_count() == q+3
                total += 1
            # Table 12. Choose the other two S points v,w as the restored
            # common copies, leaving both a,u blocked. The exceptional mask
            # uses sites 1,2,3, so both digit rows must be missed.
            e = mask([8+a, 8+u, z, 34, 37])
            for i in range(12, 18, 2):
                e |= 1 << i
            for o in (18, 23):
                allowed = mask(range(o,o+5)) & ~g[8+a] & ~g[8+u]
                e |= pick(allowed)
            assert independent(e | mask([v,w]))
            assert not e & (g[28] | g[29])
            assert e.bit_count()+2 == q
            assert 14 in masks12 and not 14 & 0xF1
    assert total == 192
    print("unshifted and shifted excesses", total, "table 12 checks", 48)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check_move()
    base_masks, masks12 = masks("123"), masks("12")
    controls()
    print("PASS")
