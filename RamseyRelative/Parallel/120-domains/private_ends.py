"""Local incidence and link checks for PrivateEnds.md. Standard library."""
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Enable assertions")


def check_tables():
    first, second = [], []
    for k in range(1, 5):
        # r = 0, private labels 1 through k, c sees all of them.
        v = range(k + 1)
        pairs = list(combinations(v, 2))
        outer, inner = [], []
        for flags in product((0, 1), repeat=len(pairs)):
            e = {p for p, keep in zip(pairs, flags) if keep}
            if any(set(combinations(t, 2)) <= e for t in combinations(v, 3)):
                continue
            root = sum(0 in p for p in e)
            inside = 2 * len(e) - root
            outer.append(7*k - inside)
            # Neither root used.
            inner.append(8*k - 2*(len(e)-root))
            if k == 4:  # c only
                inner.append(7*k - 2*(len(e)-root))
            if k >= 3:  # both roots, disallow complete bipartite
                shore = {b for a, b in e if a == 0}
                if shore and all(((a in shore) != (b in shore)) == ((a,b) in e)
                                 for a, b in pairs):
                    continue
                inner.append(7*k - inside)
        first.append(min(outer))
        second.append(min(inner))
    assert first == [6, 11, 15, 18] and second == [8, 14, 16, 19]
    print("fixed roots", first, "free roots", second)


def check_short_links():
    # A fixed pentagon plus two ordered extra vertices includes smaller
    # cases by padding with isolates. A chordless 7-cycle is immediate.
    cycle = {(i, (i+1) % 5) for i in range(5)}
    choices = [set(i for i in range(5) if bits >> i & 1) for bits in range(32)]
    choices = [s for s in choices if all(a not in s or b not in s for a, b in cycle)]
    count = 0
    for a, b, joined in product(choices, choices, (False, True)):
        if joined and a & b:
            continue
        e = cycle | {(5, i) for i in a} | {(6, i) for i in b}
        if joined:
            e.add((5, 6))
        assert any(sum(bits[i] == bits[j] for i, j in e) <= 1
                   for bits in product((0, 1), repeat=7))
        count += 1
    print("pentagon link cases", count)


def check_reuse():
    # Two disputed edges with the same pin at each end of their arcs.
    # D has triangles t-a-i and t-b-j. Root contacts use the two arms.
    triangles = {"tai", "tbj"}
    base = {"ta", "tb", "ai", "bj", "ti", "tj"}
    wings = [({"ut", "ua", "uy", "yP", "Pa", "Pi", "Pb", "Pj"}, {"Pai", "Pbj"}),
             ({"xt", "xb", "xl", "lQ", "Qt", "Qa", "Qb"}, {"Qta", "Qtb"})]
    positives = [{"ai", "bj", "ti", "tj", "ut"},
                 {"ta", "tb", "ti", "tj", "xt"}]
    for n, (extra, pins) in enumerate(wings):
        graph = {frozenset(e) for e in base | extra}
        plus = {frozenset(e) for e in positives[n]}
        actual = {frozenset(t) for t in combinations(set().union(*graph), 3)
                  if all(frozenset(p) in graph for p in combinations(t, 2))}
        expected = triangles | pins | [{"uta"}, {"xtb"}][n]
        assert actual == {frozenset(t) for t in expected}
        for t in actual:
            hits = {frozenset(p) for p in combinations(t, 2)} & plus
            assert 1 <= len(hits) <= 2
            if t & {"P", "Q"}:
                assert hits == {t - {"P", "Q"}}
    for e, f, g in [("ta", "ai", "ti"), ("tb", "bj", "tj")]:
        assert {e, f, g} & positives[0] == {f, g}
        assert {e, f, g} & positives[1] == {e, g}
    print("two local blocking arcs, one private witness per wing")


if __name__ == "__main__":
    check_tables()
    check_short_links()
    check_reuse()
