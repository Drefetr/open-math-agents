"""Construct the joint blockage example. Standard library. See Example.md."""
import json
from itertools import combinations, product
from pathlib import Path

data = json.loads(Path(__file__).with_name("input.json").read_text())
d = data["dimension"]
M = (1 << d) - 1
K = M + 20                       # group size
L = K - 1                        # ordinary labels in a group
F = 62 + 4 * L                   # first padding vertex
PADS = 4 * M + 7
N = F + 2 * PADS
C = 22 + PADS
OMIT = list(product([2, 3], [4, 5]))
CROSS = list(combinations(range(4), 2))


def bits(x):
    while x:
        bit = x & -x
        x ^= bit
        yield bit.bit_length() - 1


def mask(labels):
    r = 0
    for i in labels:
        r |= 1 << i
    return r


def interval(start, count):
    return ((1 << count) - 1) << start


def join(g, i, j):
    g[i] |= 1 << j
    g[j] |= 1 << i


def free(g, m):
    return all(g[x] & m == 0 for x in bits(m))


def base():
    g = [0] * 60
    sides = [[0] * 60 for _ in range(2)]
    for j, name in enumerate(("bare", "plus", "minus")):
        for a, b in data["edges"][name]:
            assert a < b and not (g[a] >> b & 1)
            join(g, a, b)
            for s in range(2):
                if j == 0 or j == s + 1:
                    join(sides[s], a, b)
    return g, sides


def selections(binary, triples, pool, k):
    """Exact k-sets avoiding graph edges and listed triples."""
    incident = [[] for _ in binary]
    for t in triples:
        for x in t:
            incident[x].append(tuple(y for y in t if y != x))

    def visit(g, m, left):
        if not left:
            yield 0
            return
        # Disjoint forbidden pairs each cost at least one point.
        unused = m
        room = m.bit_count() - left
        while unused and room >= 0:
            z = unused & -unused
            unused ^= z
            other = g[z.bit_length() - 1] & unused
            if other:
                unused ^= other & -other
                room -= 1
        if room < 0:
            return
        x = max(bits(m), key=lambda i: ((m & g[i]).bit_count(), len(incident[i])))
        rest = m ^ (1 << x)
        yield from visit(g, rest, left)
        h = g.copy()
        for y, z in incident[x]:
            join(h, y, z)
        for hit in visit(h, rest & ~g[x], left - 1):
            yield hit | (1 << x)

    yield from visit(binary, pool, k)


def rows(i):
    return list(map(mask, data["neutral"])) + [mask(data["link"][(x ^ 1) - 2]) for x in OMIT[i]]


def verify_old():
    g, sides = base()
    bare = [x & y for x, y in zip(*sides)]
    triangles = []
    for v in range(60):
        for w in bits(g[v]):
            common = g[v] & g[w]
            assert free(g, common)
            assert bool(common) == (not (bare[v] >> w & 1))
            triangles.extend((v, w, x) for x in bits(common) if v < w < x)
    assert g[0] == mask(range(1, 6)) and bare[0] == 2 and g[1] == 1
    assert not (g[2] >> 3 & 1 or g[4] >> 5 & 1)
    for s, h in enumerate(sides):
        assert all(free(h, nb) for nb in h)
        assert all(bool(h[x] >> y & 1) == ((i // 2) ^ (i % 2) != s)
                   for i, (x, y) in enumerate(OMIT))
    old, ext = interval(0, 60), interval(6, 54)
    limits = list(selections(bare, triangles, old, 22))
    assert limits and next(selections(bare, triangles, old, 23), None) is None
    big = list(selections(bare, triangles, old, 21))
    shared = mask(data["shared"])
    assert free(g, shared | 2) and all(shared & t for t in big)
    assert shared & ~ext == 0
    assert all(not mask(r) & 63 for r in data["neutral"])
    for i in range(4):
        library = rows(i)
        assert all(free(g, r) and all(r & t for t in limits) for r in library)
        assert mask(x for r in library for x in bits(r)) == ext | mask(x ^ 1 for x in OMIT[i])
        for r in library + [shared]:
            assert any(not r & mask(t) for t in data["neutral"])
    print(f"base edges={sum(r.bit_count() for r in g)//2} triangles={len(triangles)} "
          f"safe 21/22/23={len(big)}/{len(limits)}/0")
    for s, h in enumerate(sides):
        tops = list(selections(h, [], ext, 21))
        near = list(selections(h, [], ext, 20))
        assert not next(selections(h, [], ext, 22), None)
        assert all(r & t for i in range(4) for r in rows(i) for t in near)
        assert all(t & shared for t in selections(h, [], ext, 19))
        assert all(h[w] & shared for w in range(2, 6))
        print(f"sign {s} old exterior tops={len(tops)} nears={len(near)}")
        for w in range(2, 6):
            inside = next(t for t in tops if not t & ~(h[w] | h[w ^ 1]))
            # Repeated anchor w, two disjoint rows outside it. F projects to old tops.
            pairs = [[([10, 11], [12, 35]), ([6], [7, 35]), ([11], [7, 38]), ([6], [7, 35])],
                     [([18], [19, 41]), ([14, 15], [16, 27, 41]),
                      ([15], [14, 44]), ([18], [27, 41])]]
            r, t = map(mask, pairs[s][w-2])
            assert not r & t and not (r | t) & h[w]
            assert all(free(h, x) and all(x & u for u in tops) for x in (r, t))
            u, = [x for x in range(2, 6) if x // 2 != w // 2 and not (h[w] >> x & 1)]
            centre, = bits(h[w] & h[u] & ext)
            opp = sides[1-s]
            wit = opp[w] & opp[centre] & ext
            assert free(g, wit) and not wit & (h[w] | h[w ^ 1])
            print(f"  w={w} inside={inside:#x} packed={list(bits(r))},{list(bits(t))} "
                  f"centre={centre} witnesses={list(bits(wit))}")


def group(i):
    return interval(62 + i*L, L) | (1 << (60 + i//2))


def pad(j, bit):
    return F + 2*j + bit


def types():
    """Records (group indices, phase, old neighbours, labels of this type before padding)."""
    for f in range(2):
        yield {2*f, 2*f+1}, 0, mask(data["shared"]) | 2, 1 << (60+f)
    for i in range(4):
        lib = rows(i)
        for t in range(3*len(lib)):
            block = mask(range(62+i*L+t, 62+(i+1)*L, 3*len(lib)))
            assert block.bit_count() > 20
            yield {i}, t % 3, lib[t//3], block


def cross_edge(x, y):
    return not x[0] & y[0] and (y[1]-x[1]) % 3 == 1 and not x[2] & y[2]


def column(j):
    """Column of the first K binary affine words on the nonzero d-bit vector j."""
    v = mask(t for t in range(1 << d) if (t & j).bit_count() % 2)
    return v | ((~v & interval(0, K - (1 << d))) << (1 << d))


def build():
    """Full ambient adjacency as bitsets. Only the signed edges in input.json are marked."""
    old, _ = base()
    g = old + [0] * (N - 60)
    records = list(types())
    quotient = [0] * len(records)
    for i, j in combinations(range(len(records)), 2):
        if cross_edge(records[i], records[j]):
            join(quotient, i, j)
    assert all(free(quotient, r) for r in quotient)
    for i, (idx, _, nb, block) in enumerate(records):
        for x in bits(nb):
            g[x] |= block
        for j in bits(quotient[i]):
            nb |= records[j][3]
        for v in bits(block):
            g[v] |= nb
        for j in range(4):
            if j not in idx:
                assert (nb & group(j)).bit_count() > 20
    for j in range(PADS):
        join(g, pad(j, 0), pad(j, 1))

    def attach(j, b, block):
        x = pad(j, b)
        g[x] |= block
        z = 1 << x
        for v in bits(block):
            g[v] |= z

    # Fill both directions of the incidence matrix. Flipping a coordinate
    # XORs the mask of both endpoints at that coordinate.
    zero = interval(0, 2*M) // 3
    flips = [mask(2*(j-1)+b for j in range(1, M+1) if j & (1 << k) for b in (0, 1))
             for k in range(d)]
    patterns = [zero]
    for flip in flips:
        patterns += [r ^ flip for r in patterns]
    patterns += [r ^ interval(0, 2*M) for r in patterns[:K-len(patterns)]]
    for i in range(4):
        g[60+i//2] |= zero << pad(i*M, 0)
        for t in range(1, K):
            g[62+i*L+t-1] |= patterns[t] << pad(i*M, 0)
    for j in range(M):
        ones = column(j+1)
        assert not ones & 1 and ones.bit_count() < M and K - ones.bit_count() < M
        for i in range(4):
            b = (ones >> 1) << (62 + i*L)
            g[pad(i*M+j, 1)] |= b
            g[pad(i*M+j, 0)] |= group(i) ^ b
    for j, ij in enumerate(CROSS):
        for bit, i in enumerate(ij):
            attach(4*M+j, bit, interval(62+i*L, L))
    # Compare every column to the separately generated ordinary incidence rows.
    width = (N + 7) // 8
    transposed = [g[x].to_bytes(width, "little") for x in range(F, F+2*M)]
    for t in range(1, K):
        label = 62 + t - 1
        byte, bit = divmod(label, 8)
        bitmask = 1 << bit
        assert patterns[t] == mask(j for j, col in enumerate(transposed) if col[byte] & bitmask)
    return g


def check_example():
    verify_old()
    assert d >= 6
    g = build()
    base_g, sides = base()
    assert g[1] == mask((0, 60, 61)) and not g[60] >> 61 & 1
    print(f"host n={N} C={C} edges={sum(x.bit_count() for x in g)//2} "
          f"private pairs per group={M} group size={K} padding={PADS}")
    print(f"reserve={pad(PADS-1,0)},{pad(PADS-1,1)}")
    ext = interval(6, N-6)
    for i, (a, c) in enumerate(OMIT):
        s = (i // 2) ^ (i % 2)
        h = [sides[s][x] | (g[x] & ~base_g[x]) for x in range(60)] + g[60:]
        x = 60 + i//2
        trace = group(i)
        for j in range(PADS):
            if j // M == i:
                continue
            if j < 4*M:
                bit = int(j // (2*M) == i // 2)
            elif j < 4*M+6:
                bit = int(i == CROSS[j-4*M][0])
            else:
                bit = 0
            trace |= 1 << pad(j, bit)
        assert trace.bit_count() == C-2 and free(h, trace) and not trace & (h[a] | h[c])
        assert trace & h[1] == 1 << x
        blocks = [next(bits(h[x] & h[v] & ext)) for v in (a, c)]
        print(f"sign {s} pair={a},{c} near={trace.bit_count()} sole p-hit={x} "
              f"J-blockers={blocks}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check_example()
