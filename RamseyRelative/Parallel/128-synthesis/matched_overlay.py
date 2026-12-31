"""Small regression controls for MatchedOverlay.md."""
from collections import Counter
from itertools import combinations, product
from fractions import Fraction
from math import factorial
from cut_rewiring import edge, conflicts, powers, rank
from shore_copies import neighbours


def decoder():
    # Sites A,B lose both contacts to D. The last component supplies
    # an actual triangle of labels and an additional bare pair.
    old = set("abdxyefghk")
    g = {edge(i, x) for i in "abd" for x in "xy"}
    g |= {edge(*p) for p in ("ef", "fg", "ge", "hk")}
    sites = set("ABDEFGH")
    q = {edge(i, "D") for i in "AB"}
    rows = {i: neighbours(g, i.lower()) for i in sites}
    b = {edge(i, j) for i, j in combinations(sites, 2)
         if edge(i.lower(), j.lower()) in g}
    assert not q & b and not any(len(t) == 3 and any(e <= t for e in q)
                                 for t in conflicts(sites, q | b))
    cap = rank(old, g)+1
    old_bad = conflicts(old, g)
    graph = g | q | b | {edge(i, x) for i in sites-set("AB") for x in rows[i]}
    bad = conflicts(old | sites, graph)
    assert q | old_bad <= bad
    assert all(any(edge(x, y) not in graph for x, y in combinations(t, 2))
               for t in combinations(old | sites, 4))
    counts = Counter()
    for choice in combinations(old | sites, cap+1):
        e = set(choice)
        if any(p <= e for p in bad):
            continue
        u, j = e & old, e & sites
        j0 = {i for i in j if i.lower() not in u}
        lost = {(i, x) for i in j0 for x in rows[i] & u if edge(i, x) not in graph}
        match = max((m for m in powers(lost) if len({v for p in m for v in p})
                     == 2*len(m)), key=len)
        t = len(match)
        for cover in combinations({v for p in lost for v in p}, t):
            c = set(cover)
            if not all(c.intersection(p) for p in lost):
                continue
            s = (u-c) | {i.lower() for i in j0-c}
            assert not any(p <= s for p in old_bad)
            assert cap-len(s) == len(j-j0)+t-1 >= 1
            phi = {i: dict(match)[i] if i in c else i.lower() for i in j}
            assert set(phi.values()) <= s and len(set(phi.values())) == len(j)
            counts["old cover"] += bool(c & u)
            counts["two targets"] += len(c & j0) == 2
            counts["repeats"] += bool(j-j0)
            counts["new label"] += bool(j0-c)
    assert all(counts.values()) and len(counts) == 4
    print("Decoder checks:", dict(counts))


def split():
    # Two red sites and one common blue rival. Conditional probabilities
    # refer to the original independent sample, before duplicate removal.
    v = set("abdxye")
    g = {edge(i, x) for i in "abd" for x in "xy"}
    a = set("xye")
    hits = total = 0
    for blue in v:
        allowed = a & neighbours(g, blue)
        good = {i for i in v if i in a or neighbours(g, i) & allowed}
        successes = sum(i in good and j in good for i, j in product(v, repeat=2))
        mu = Fraction(2*len(good), len(v))
        assert Fraction(successes, len(v)**2) <= mu**2/factorial(2)
        hits += successes
        total += len(v)**2
    assert 0 < hits < total
    assert Fraction(1, 2**3) >= Fraction(1, 4**2)
    print("Shared rival, two red successes:", hits, "of", total)


if __name__ == "__main__":
    decoder()
    split()
