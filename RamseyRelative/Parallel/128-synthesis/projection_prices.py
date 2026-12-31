"""Finite checks for ProjectionPrices.md. Run with assertions enabled."""
from functools import lru_cache
from itertools import combinations
from cut_rewiring import conflicts, edge, powers, safe
from shore_copies import neighbours


def module():
    g = set()
    for i in (1, 2, 3):
        a, b = ("v", "u") if i == 3 else ("u", "v")
        rim = [b, "x"+str(i if i != 3 else 1)] + [c+str(i) for c in "yzw"]
        g.update(edge(a, t) for t in rim)
        g.update(edge(t, q) for t, q in zip(rim, rim[1:]+rim[:1]))
    for t in ["v"] + [c+str(i) for i in (1, 2, 3) for c in "zw"]:
        g.add(edge(t, "l"+t))
    return set().union(*g), g


def build(v, g, rows):
    a = set(rows)
    out = v | {x+"'" for x in a}
    h = g | {edge(x+"'", y+"'") for x, y in combinations(a, 2) if edge(x, y) in g}
    for x, k in rows.items():
        n = neighbours(g, x)
        assert k <= n and not any(t <= k for t in g)
        lost = n & set().union(*(neighbours(g, t) for t in k))
        assert not lost & a
        h.update(edge(x+"'", y) for y in n-lost)
    return out, h


def profile(v, g, labels):
    """Branch on a forbidden set, with a fixed selected subset of labels."""
    bad = conflicts(v, g)

    @lru_cache(None)
    def best(s):
        for t in bad:
            if t <= s:
                return max((best(s-{x}) for x in t-labels), default=-1)
        return len(s)

    return [best(frozenset(v-labels | q)) for q in powers(sorted(labels))]


def controls():
    v, g = module()
    assert not any(all(edge(a, b) in g for a, b in combinations(t, 2))
                   for t in combinations(v, 4))
    assert profile(v, g, set("uv")) == [12, 11, 11, 11]
    base = {t for t in v if t[0] in "lxy"}
    full = dict(u=set(), v=set())
    small = dict(u={"v"}, v={"u", "lv"})
    large = dict(u={"v", "y1", "y2"}, v={"u", "lv", "y3"})
    results = []
    for rows in (full, small, large):
        out, h = build(v, g, rows)
        results.append(profile(out, h, {"u'", "v'"}))
        bad = conflicts(out, h)
        if rows == small:
            assert not any(t <= base | {"u'"} for t in bad)
            assert {t for t in conflicts(v, g) if t <= base | {"u"}} == {
                frozenset(("u", "x"+i, "y"+i)) for i in "12"}
        if rows == large:
            assert not any(t <= {"u'", "z1", "w1"} for t in bad)
            assert frozenset(("u", "z1", "w1")) in conflicts(v, g)
    assert list(map(max, results)) == [13, 13, 12]
    print("Copy profiles (none, u, v, both):", results)
    # Every maximum takes the two y points and the private leaf.
    for fixed in ("y1", "y2", "lv"):
        assert profile(v, g, {fixed}) == [11, 12]
    ranks = []
    for t in ("y1", "z1"):
        for q in ("y2", "z2"):
            for f in ("y3", "z3"):
                rows = dict(u={"v", t, q}, v={"u", "lv", f})
                out, h = build(v, g, rows)
                rank = max(profile(out, h, {"u'", "v'"}))
                assert rank == 12 + int((t, q) == ("z1", "z2"))
                ranks.append(rank)
    assert ranks.count(13) == 2
    print("Greedy failure probability:", ranks.count(13)/len(ranks))


def packing(triangular):
    # One wheel with an optional sample triangle away from
    # the bare sample edge. Check all output selections on this small host.
    v = set("uvxyzw")
    g = {edge("u", t) for t in "vxyzw"} | {edge(a, b) for a, b in zip("vxyzw", "xyzwv")}
    rows = dict(u={"v"}, v={"u"})
    if triangular:
        v.update("pq")
        g.update({edge("u", "p"), edge("u", "q"), edge("p", "q")})
        rows.update(p=set(), q=set())
    a = set(rows)
    out, h = build(v, g, rows)
    old = safe(v, g)
    intrinsic = safe(a, {t for t in g if t <= a})
    cap = max(map(len, old))
    price = [cap-max(len(t) for t in old if len(t & a) >= q)
             for q in range(1+max(map(len, intrinsic)))]
    errors = 0
    for choice in safe(out, h):
        u = v & choice
        j = frozenset(t[:-1] for t in choice-v)
        assert j in intrinsic
        bad = {t for t in conflicts(v, g) if t <= u | j}
        if not bad:
            continue
        errors += 1
        assert all(len(t) == 3 and t & (j-u) and t & (u-a) for t in bad)
        if not triangular:
            assert all(len(t & a) == 1 for t in bad)
        for z in powers(set().union(*bad)):
            if all(z & t for t in bad):
                assert len(u & j)+len(z) >= len(choice)-cap+price[len(j-z)]
    assert errors
    print("Sample triangle:", triangular, "selections with projection errors:", errors)


if __name__ == "__main__":
    controls()
    packing(False)
    packing(True)
