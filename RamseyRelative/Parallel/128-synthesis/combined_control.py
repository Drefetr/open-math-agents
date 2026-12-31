"""Exact, exponential checks for one supplied small control. No graph search."""
from itertools import combinations
from cut_rewiring import edge, powers, safe, conflicts, rank


def independent(s, edges):
    return not any(e <= s for e in edges)


def screen(v, g, m):
    """m[i] must be the exact M(i) for 0 <= i <= the actual cap."""
    ss = safe(v, g)
    c = max(map(len, ss))
    if m[0] != 0 or any(m[i] < m[i-1]+2 for i in range(1, c+1)):
        raise ValueError("inconsistent M values")
    ell = m[c]+1-len(v)
    for s in ss:
        if len(s) == c:
            p = max((p for p in powers(s) if independent(p, g)), key=len)
            k = c-len(p)
            if ell > m[k]-k:
                return c, ("top deficit", s, p)
    for s in ss:
        for p in powers(s)[1:]:
            if independent(p, g):
                outside = {y for y in v-s if any(edge(x, y) in g for x in p)}
                if len(outside)+len(p) <= m[c]-m[c-len(p)]:
                    return c, ("pool", s, p, outside)
    return c, None


def witnesses(v, g, c):
    """Require every mark to have a witness. Keep all, including multi-tip."""
    triangles = [t for t in conflicts(v, g) if len(t) == 3]
    marks = {e for t in triangles for e in g if e <= t}
    if not marks:
        return (), ("no marked edge",)
    tests = set()
    for e in marks:
        ws = [w for w in safe(v, g-{e}) if len(w) == c+1]
        if not ws:
            return (), ("no erasure witness", e)
        for w in ws:
            for a in e:
                t = w-(e-{a})
                for b in w-e:
                    if e | {b} in triangles:
                        tests.add((t, a, b))
    return tests, None


def repair(v, g, c, t, sites):
    """Keep both induced shores. Change crossing edges only at sites in t."""
    exterior = v-t
    inside = {e for e in g if e <= exterior}
    choices = [p for p in powers(exterior) if independent(p, inside)]
    # Sites not being opened may retain crossing triangles. Test the actual
    # graph at each leaf so their changed supports are recomputed.
    fixed = {e for e in g if not (e & sites and e & exterior)}

    def visit(rest, f):
        if not rest:
            if rank(v, f) <= c:
                return f
            return None
        a = next(iter(rest))
        blocked = {z for z in exterior if any(
            edge(a, b) in f and edge(b, z) in f for b in t-{a})}
        for row in choices:
            if row.isdisjoint(blocked):
                out = visit(rest-{a}, f | {edge(a, z) for z in row})
                if out is not None:
                    return out
        return None

    return visit(sites, fixed)


def check(v, g, m):
    """Use frozenset edges on vertex set v. Return the first escape or pass."""
    v, g = frozenset(v), frozenset(g)
    if not v or any(len(e) != 2 or not e <= v for e in g):
        raise ValueError("expected a nonempty simple graph")
    if any(all(edge(*p) in g for p in combinations(q, 2)) for q in combinations(v, 4)):
        return ("four-clique",)
    c, failure = screen(v, g, m)
    if failure:
        return failure
    tests, failure = witnesses(v, g, c)
    if failure:
        return failure
    for t, a, b in tests:
        out = repair(v, g, c, t, {a, b})
        if out is not None:
            return "pair repair", t, a, b, out
    for t in {t for t, _, _ in tests}:
        out = repair(v, g, c, t, t)
        if out is not None:
            return "whole cut repair", t, out
    return "passed specified tests", c, len(tests)


if __name__ == "__main__":
    # Unit fixtures exercise individual gates even when earlier ones reject.
    v = frozenset(range(3))
    g = {edge(*p) for p in combinations(v, 2)}
    assert check(v, g, (0, 2, 5))[0] == "top deficit"
    ts, failure = witnesses(v, g, 2)
    assert not ts and failure[0] == "no erasure witness"
    from forced_shores import V, edges
    all_tests, failure = witnesses(V, edges, 6)
    assert failure is None and len(all_tests) == 960
    assert rank(V, edges) == 6 and frozenset({0,1,2,3,4,7}) in safe(V, edges)
    assert independent({0,2,4}, edges)
    for a, b in combinations(v, 2):
        t = frozenset({a, b})
        out = repair(v, g, 2, t, {a, b})
        assert out is not None and not any(len(q) == 3 for q in conflicts(v, out))
    v = frozenset(range(6))
    g = {edge(*p) for p in [(2,3),(2,4),(3,4),(0,3),(0,4),(0,5),(1,2),(1,5)]}
    t = frozenset((0, 1))
    out = repair(v, g, 3, t, t)
    assert out is not None and rank(v, out) <= 3
    assert all(not q & t for q in conflicts(v, out) if len(q) == 3)
    print("top screen, erasure orientations and direct repairs passed")
