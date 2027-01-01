"""Checks for QuotientReturns, using only constructed graphs."""
from itertools import combinations
from protected_payment import edge, host, safe, subsets
from spine_refunds import graph


def check(r):
    w, q, d = [set(f"{c}{i}" for i in range(r)) for c in "wqd"]
    g = graph("zxy", "zuv", "zxu")
    for t in w:
        g |= graph(("x", "u", t))
    for t in q:
        g |= graph(("y", t, "a"), ("v", t, "b"))
        g.add(edge(t, "d"+t[1:]))
    old = host(g)
    cap = 2*r+5
    assert safe(old, set("zyvab") | w | d)
    h = {f for f in old if "z" not in f}
    skeleton = set().union(*(graph(f) for f in h))
    assert host(skeleton) == h

    def common(a, b):
        return {t for t in set().union(*skeleton)
                if edge(t, a) in skeleton and edge(t, b) in skeleton}

    assert common("x", "u") == w and common("y", "v") == q
    labels = set().union(*skeleton)
    demands = {t: {t} for t in labels}
    demands.update(i=set("xy"), j=set("uv"))
    block = {t: t for t in labels}
    block.update(x="i", y="i", u="j", v="j", i="i", j="j")
    quotient = {edge(block[a], block[b]) for a, b in skeleton}
    assert len(quotient) == len(skeleton) and all(len(e) == 2 for e in quotient)
    qc = host(quotient)
    for f in h:
        assert frozenset(block[a] for a in f) in qc
    output = {edge("x", "y"), edge("u", "v")}
    for s, t in combinations(demands, 2):
        if block[s] != block[t] and any(edge(a, b) in skeleton
                                       for a in demands[s] for b in demands[t]):
            output.add(edge(s, t))
    new = host(output)
    assert edge("x", "y") in new and edge("u", "v") in new
    assert len(demands) == len(labels)+2
    bad = set("ijyvab") | w | d
    assert safe(host(output-{edge("i", "j")}), bad)
    assert len(bad) == cap+1 and not safe(new, bad)
    if r <= 2:
        assert all(len(s) <= cap for s in subsets(labels | {"z"}) if safe(old, s))
        for s in subsets(demands):
            if safe(new, s):
                a = set().union(*(demands[t] for t in s))
                assert len(s) <= len(a) <= cap and safe(old, a)


def three_classes():
    # Three size-three templates, with a triangle using one label per class.
    t = {edge(i, (i+j) % 8) for i in range(8) for j in (1, 4)}
    assert host(t) == t
    assert max(len(a) for a in subsets(range(8)) if safe(t, a)) == 3
    labels = {0, 2, 5}
    assert safe(t, labels)
    sites = set(range(8))-labels
    demands = {(c, i): {(c, j) for j in labels if edge(i, j) in t}
               for c in range(3) for i in sites}
    triangle = frozenset((c, 0) for c in range(3))
    g = {edge((c, i), (c, j)) for c in range(3) for i, j in t if i in sites and j in sites}
    g |= {edge(a, b) for a, b in combinations(demands, 2)
          if a[0] != b[0] and demands[a] & triangle and demands[b] & triangle}
    conflicts = host(g)
    assert len(demands) == 15
    for s in subsets(demands):
        if safe(conflicts, s):
            a = set().union(*(demands[i] for i in s))
            assert not triangle <= a and len(a) >= len(s)


if __name__ == "__main__":
    three_classes()
    for r in (1, 2, 5):
        check(r)
    print("Quotient returns: Ramsey lift, interacting sites and reverse price passed")
