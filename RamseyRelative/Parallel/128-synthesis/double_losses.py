"""Regression controls for DoubleLosses.md."""
from itertools import combinations
from cut_rewiring import conflicts, edge, powers, safe


def module(points):
    v = set("ilw"+points)
    g = {edge("l", "w")} | {edge(i, x) for i in "il" for x in points}
    old = safe(v, g)
    top = max(map(len, old))
    assert top == 1+len(points)
    if len(points) == 2:
        assert [u for u in old if len(u) == top] == [set("xyw")]
    for left in powers(points):
        rows = {"I": left, "L": set(points+"w")-left}
        out = g | {edge("I", "L")} | {
            edge(i, x) for i, row in rows.items() for x in row}
        excess = [e for e in safe(v | set("IL"), out) if len(e) > top]
        repeats = lambda e: sum(i in e and i.lower() in e for i in "IL")
        if len(points) == 1 and not left:
            assert set("xwI") in excess and set("iwI") in excess
            assert max(map(repeats, excess)) == 1
        if len(points) == 2:
            assert bool(excess) == (not left)
            if not left:
                assert excess == [set("xywI")]
        if excess:
            best = max(map(repeats, excess))
            for e in excess:
                if repeats(e) == best == 0:
                    i, = e & set("IL")
                    assert len((e & set(points))-rows[i]) >= 2
    print("Module checked with contested points:", points)


def closure():
    # The two sites A,B lie in one label component at x.
    # Only A has a template rival C there.
    old = set("abcx")
    g = {edge(*pair) for pair in ("ab", "ax", "bx", "cx")}
    sites = set("ABC")
    graph = g | {edge(*p) for p in ("AB", "AC", "Ab", "Ba", "Cx")}
    bad = conflicts(old | sites, graph)
    assert edge("A", "C") in bad
    # AB is bare here. Add an independent second tip to support it.
    old.add("z")
    graph |= {edge(i, "z") for i in "abAB"}
    bad = conflicts(old | sites, graph)
    ok = lambda u: not any(p <= u for p in bad)
    chosen = set("ABx")
    assert ok(chosen) and all(ok(chosen | {i}) for i in "ab")
    assert not ok(chosen | set("ab"))
    assert ok((chosen-{"x"}) | set("ab"))
    assert all(any(edge(*p) not in graph for p in combinations(t, 2))
               for t in combinations(old | sites, 4))
    print("Joint loss needs the two-label triangle record")


if __name__ == "__main__":
    module("x")
    module("xy")
    closure()
