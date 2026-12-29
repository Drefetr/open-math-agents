"""Finite controls for Endpoints.md. Standard library only."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import re

from check import G52, audit, edges, graph, solver, subsets, witness

# Kolodyazhny, https://www.ramseygraphs.org/graph/3-14-66-1/adjacency.txt
G66 = "~?@AARB?Q?EC?_?F@B?CEO@?_???OSEH?O??O@AWO??HOQ_?ZO?`]COL?@ACG??H?O?KBU?@?I???wO?K?IPYBABOO_OW?U??a?@?GOF_?OO_GA`_{?OGr??hV?a@AhGCSGb_w?k?C?V_`SX?EG??__O_A?AgAH?g?CGw`??H_o_WOE?_@?@?]Ca??OQGF???O_AOE????@aJg?C??c@_CoA?eA?O??@WCAX?S?AO?B?Cgm??C??_e__A?CgNOP??@?ICwcC?CgA_AI@EGHA??EC??J`[?CD_?i?GpAG??E?@GT?H__dOw??W_?E_{?@??QC??tTGcS?@?A?MJCGWB@@K?AF_?AQ@@???An_O?"
TWO = "09 0A 0D 15 16 19 1B 23 27 2A 2C 38 39 3D 46 49 4B 4C 57 5A 5C 6A 6D 79 7B 8A 8B 8C BD CD"
THREE = "04 05 06 13 15 17 1A 23 24 28 29 36 47 4A 58 59 67 6A 79 8A"
ROWS = "AXY AX AX BUW BU B R WS UWS YT YJ".split()


def tables():
    paper = Path(__file__).with_name("Endpoints.md").read_text()
    assert re.findall(r"^edges   (.*)$", paper, re.M) == [TWO, THREE]
    assert re.findall(r"^row     (.*)$", paper, re.M)[1].split() == ROWS
    src = Path(__file__).with_name("Endpoints.lean").read_text()
    for definition, literal in [("twoFree", TWO), ("threeFree", THREE)]:
        body = src.split("def "+definition+" ", 1)[1].split(":=", 1)[1].split("\n\n")[0]
        clauses = re.findall(r"\(([a-n]) && (\([a-n |]+\)|[a-n])\)", body)
        assert len(clauses) == body.count("&&")
        found = [(ord(x)-97, ord(y)-97) for x, ys in clauses for y in re.findall("[a-n]", ys)]
        assert sorted(found) == edges(literal) and body.count("||") == len(found)-1
    permitted = set(map(frozenset, combinations("xyzab", 2))) - {frozenset("ab")}
    audit("two shared", "xxxyyyzzzaabb.", TWO, permitted,
          lambda mask: max(len(mask & set("xyz")), len(mask & set("ab"))))

    g = graph(11, THREE)
    for i, j in edges(THREE):
        assert not set(ROWS[i]) & set(ROWS[j])
        assert not set("RT") <= set(ROWS[i]+ROWS[j])  # XU might be absent
    hist = Counter()
    for sites in subsets(range(11)):
        if any(g[i] & sites for i in sites):
            continue
        hist[len(sites)] += 1
        if len(sites) < 3:
            continue
        m = set().union(*(ROWS[i] for i in sites))
        for z in subsets("XYUW"):
            if z & m or any(set(e) <= z for e in ("XW", "YU", "YW")):
                continue
            left = set(u for u, row in zip("dXY", "BRS") if row in m or u in z)
            right = set(u for u, row in zip("cUW", "ATJ") if row in m or u in z)
            if "A" not in m:
                right.clear()
            assert len(sites)+len(z) <= 2+max(len(left), len(right))
    print("three shared", *[hist[i] for i in range(6)])


def paired():
    # Letters 0..2 and 3..5, then digits 0..4.
    k = [0, 1, 0, 1, 2]
    pairs = {(i, j+3) for i in range(3) for j in range(3) if i != j}
    pairs |= {tuple(sorted((6+i, 6+(i+1)%5))) for i in range(5)}
    pairs |= {(a+offset, 6+i) for i, a in enumerate(k) for offset in (0, 3)}
    g = graph(11, ' '.join(f"{i:X}{j:X}" for i, j in pairs))
    best = solver(g)
    hist = Counter()
    for sites in subsets(range(11)):
        if any(g[i] & sites for i in sites):
            continue
        hist[len(sites)] += 1
        letters = sites & set(range(6))
        digits = sorted(i-6 for i in sites if i >= 6)
        assert len(sites) <= 4 and (len(sites) <= 2 or letters)
        if len(sites) == 4:
            i, j = digits
            if k[i] != k[j]:
                assert letters == {3-k[i]-k[j], 6-k[i]-k[j]}
    print("paired", *[hist[i] for i in range(5)])
    # Independently maximize over allowed letters for each digit set.
    assert best(frozenset(range(11))) == 4 and best(frozenset(range(6, 11))) == 2
    for digits in subsets(range(6, 11)):
        if any(g[i] & digits for i in digits):
            continue
        allowed = frozenset(range(6)) - set().union(*(g[i] for i in digits))
        if digits:
            assert best(allowed) == 2
        if len(digits) == 2 and len({k[i-6] for i in digits}) == 2:
            assert best(allowed - set(range(3))) == best(allowed & set(range(3))) == 1

    # Seven-vertex criterion. The distinguished old vertices X,Y and U,V,W
    # form K_{2,3}. Lowercase letters are their T rows.
    rows = "aY aX aXY bVW bUW bUVW Xu Vy Ux Yv w".split()
    for i, j in pairs:
        assert not set(rows[i]) & set(rows[j])
        assert not set("uv") <= set(rows[i]+rows[j])
    for z in subsets("XYUVW"):
        if z & set("XY") and z & set("UVW"):
            continue
        for used in subsets("abxyuvw"):
            if any(v.lower() in used for v in z):
                continue
            live = frozenset(i for i, r in enumerate(rows) if not set(r) & (used | z))
            # Restore one shore after dropping the distinguished vertices.
            p = int("b" not in used) + sum(v in z or ("b" not in used and
                     v.lower() not in used) for v in "XY")
            r = int("a" not in used) + sum(v in z or ("a" not in used and
                     v.lower() not in used) for v in "UVW")
            assert best(live)+len(z) <= 2+max(p, r)


def bits(a):
    while a:
        bit = a & -a
        yield bit.bit_length()-1
        a -= bit


def selections(g, pool, need, chosen=0):
    if not need:
        yield chosen
        return
    while pool.bit_count() >= need:
        bit = pool & -pool
        pool -= bit
        yield from selections(g, pool & ~g[bit.bit_length()-1], need-1, chosen | bit)


def reaches(g, a, k):
    if not k:
        return True
    if a.bit_count() < k:
        return False
    i = max(bits(a), key=lambda j: (g[j] & a).bit_count())
    rest = a ^ (1 << i)
    return reaches(g, rest & ~g[i], k-1) or reaches(g, rest, k)


def hit(g, remaining, available):
    if not remaining:
        return True
    row = min(remaining, key=lambda t: (available & t).bit_count()) & available
    for v in bits(row):
        available ^= 1 << v
        if hit(g, [t for t in remaining if not t >> v & 1], available & ~g[v]):
            return True
    return False


def maximal_hit(g, family, allowed):
    # Bron-Kerbosch on the complement. The mask left indexes unmet sets.
    see = [0]*len(g)
    for i, t in enumerate(family):
        for j in bits(t):
            see[j] |= 1 << i

    def visit(p, x, left):
        if not (p | x):
            return not left
        pivot = max(bits(p | x), key=lambda i: (p & ~(g[i] | 1 << i)).bit_count())
        for i in bits(p & (g[pivot] | 1 << pivot)):
            p ^= 1 << i
            if visit(p & ~g[i], x & ~g[i], left & ~see[i]):
                return True
            x |= 1 << i
        return False

    return visit(allowed, 0, (1 << len(family))-1)


def critical():
    g, count = witness(G52, 52, 11, 281, ((17, 23), (27, 50)))
    assert count == 12099
    vertices = range(52)
    full = (1 << 52)-1
    through = [[] for _ in vertices]
    together = [0]*52
    for t in selections(g, full, 11):
        assert t.bit_count() == 11
        for i in bits(t):
            assert not g[i] & t
            together[i] |= t
            through[i].append(t ^ (1 << i))
    assert all(together[v] == full ^ g[v] for v in vertices)
    far = [(i, j) for i, j in combinations(vertices, 2) if not g[i] >> j & 1 and not g[i] & g[j]]
    assert len(far) == 7
    for c in vertices:
        for d in bits(g[c]):
            t = full & ~(g[c] | g[d])
            if c < d:
                assert next(selections(g, t, 10), 0) and reaches(g, t, 10)
            if g[c].bit_count() == 11:
                assert (g[c] ^ (1 << d)) in through[d]
            else:
                assert not hit(g, through[d], t)
                assert not maximal_hit(g, through[d], t)
    print("all edges critical, far", far, "no single hits")
    c, d, x, y, u, v, w = core = (1, 16, 9, 29, 4, 13, 41)
    assert all(g[i].bit_count() == 11 for i in core)
    assert all(g[i] >> j & 1 for i in (c, u, v, w) for j in (d, x, y))
    t = full & ~(g[c] | g[d])
    assert not (t & g[x] & g[y] or t & g[w] & (g[u] | g[v]))
    assert t & g[u] & g[v] == 1 << 26
    print("seven labels", *core)
    assert set(bits(g[0] & g[12])) == set(bits(g[12] & g[51])) == {39, 43}
    assert set(bits(g[0] & g[51])) == {39, 40, 43}

    # Directly build the output on the 50 old points and 11 new ones.
    old = [i for i in vertices if i not in (c, d)]
    l, b = g[c] ^ (1 << d), g[d] ^ (1 << c)
    rows = [l ^ (1 << x), l ^ (1 << y), l, b ^ (1 << u), b ^ (1 << v), b,
            (1 << x) | (g[u] & t), (1 << v) | (g[y] & t),
            (1 << u) | (g[x] & t), (1 << y) | (g[v] & t), g[w] & t]
    site = graph(11, "04 05 13 15 23 24 67 78 89 9A 6A 06 36 17 47 08 38 19 49 2A 5A")

    def adjacent(i, j):
        if j < 50:
            return g[old[j]] >> old[i] & 1
        if i < 50:
            return rows[j-50] >> old[i] & 1
        return int(i-50 in site[j-50])

    seq = ''.join(str(adjacent(i, j)) for j in range(61) for i in range(j))
    data = chr(63+61) + ''.join(chr(63+int(seq[i:i+6], 2)) for i in range(0, len(seq), 6))
    assert seq.count('1') == 368
    assert witness(data, 61, 13, 368)[1] == 18217


if __name__ == "__main__":
    tables()
    paired()
    critical()
    assert witness(G66, 66, 13, 420)[1] == 69092
