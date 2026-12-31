"""Exact face checks for ExactSwitches.md."""
from itertools import combinations, product
from cut_rewiring import edge, conflicts, safe, powers


def holds(bad, t):
    return not any(p <= t for p in bad)


def square():
    old = set("xyuvz")
    g = {edge("x", "y")}
    fixed = set()
    for label, site in zip("uv", "ij"):
        for x in "xy":
            tip = label+x
            old.add(tip)
            g.update((edge(label, x), edge(label, tip), edge(x, tip)))
            fixed.add(edge(site, tip))
    assert not any(all(edge(*p) in g for p in combinations(t, 2))
                   for t in combinations(old, 4))
    cap = 1+max(map(len, safe(old, g)))
    dummy = set(range(cap-2))
    vertices = old | set("ij") | dummy
    selections = [set("xy") | {s} | dummy for s in "ij"]
    assert all(len(t) == cap+1 for t in selections)
    def faces(thin):
        cases = []
        for bits in product((0, 1), repeat=2):
            graph = g | {edge("i", "j")} | {p for p in fixed if not thin or "i" not in p}
            graph.update(edge(x, "ji"[b]) for x, b in zip("xy", bits))
            bad = conflicts(vertices, graph)
            cases.append(tuple(holds(bad, t) for t in selections))
        return cases
    assert faces(False) == [(True, False), (True, True), (True, True), (False, True)]
    assert faces(True)[::2] == [(True, False), (False, True)]
    print("Two-event square and thinned switch passed at cap", cap)


def support_switch():
    # i gains x. Old part xy closes i, while old part tz gains a tip
    # supporting its previously bare site contact it.
    old = set("uvxtyszb")
    g = {edge("u", "x"), edge("v", "x"), edge("u", "t"), edge("x", "t")}
    g.update(edge(*p) for p in ("uy", "xy", "us", "ys", "vb"))
    cases = []
    for owner in "ji":
        graph = g | {edge(*p) for p in ("ij", "it", "iy", "is", "jb")} | {edge(owner, "x")}
        bad = conflicts(old | set("ij"), graph)
        cases.append(tuple(holds(bad, set(t)) for t in ("ixy", "itz")))
    assert cases == [(True, False), (False, True)]


def gaining_corner():
    # Adding both ends of a link edge cannot turn a closed row into
    # an open one by either single addition independently.
    v = set(range(5))
    optional = list(combinations(v, 2))[1:]
    tested = 0
    for edges in powers(optional):
        g = {edge(*p) for p in edges} | {edge(0, 1)}
        if any(all(edge(*p) in g for p in combinations(t, 2)) for t in combinations(v, 3)):
            continue
        for base in powers(v-{0, 1}):
            for u in powers(v):
                def opened(row):
                    seen = row & u
                    return (not any(p <= seen for p in g)
                            and all(any(x in p and p <= row for p in g) for x in seen))
                if not opened(base):
                    assert not (opened(base | {0}) and opened(base | {1}))
                    tested += 1
    print("Closed link configurations:", tested)


if __name__ == "__main__":
    square()
    support_switch()
    gaining_corner()
