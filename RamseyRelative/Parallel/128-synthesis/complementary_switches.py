"""Direct frozen-conflict checks for ComplementarySwitches.md."""
from itertools import combinations
from fractions import Fraction as F
from cut_rewiring import conflicts, edge, powers


def check(q, grouped):
    # Two banks of q pentagons, each with sinks 0,2 and nonsinks 1,3,4.
    graph, base, pair, pieces, extra = set(), set(), {}, [], []
    for j in range(2*q):
        a = 8*j
        base.update(range(a, a+5))
        pieces.append(set(range(a, a+8)))
        graph.update(edge(a+i, a+(i+1)%5) for i in range(5))
        for i, t, row in [(1, 5, (0, 1, 2)), (3, 6, (2, 3, 4)), (4, 7, (0, 4))]:
            pair[a+i] = a+t
            graph.update(edge(a+t, a+v) for v in row)
    for j in range(q):
        x = 16*q+3*j
        extra.append(x)
        base.update([x+1, x+2])
        graph.add(edge(x+1, x+2))
        graph.update(edge(x, y) for y in (x+1, x+2, 8*j+3, 8*j+4, 8*(q+j)+5))
        pieces.append({x, x+1, x+2})
    all_points = base | set(pair.values()) | set(extra)
    bad = conflicts(all_points, graph)
    safe = lambda u: not any(e <= u for e in bad)
    assert safe(base) and safe(set(pair.values()))
    assert all(safe({y for y in all_points if edge(x, y) in graph}) for x in all_points)
    assert all(len(e & base) == 2 for e in bad if e & base and e-base)
    assert sum(max(len(u) for u in powers(part) if safe(u)) for part in pieces) == len(base)

    def price(f, xs):
        relevant = set().union(*(e & f for e in bad if e & xs and e <= f | xs))
        return min(len(d) for d in powers(relevant) if safe((f-d) | xs))

    left = {i for i in pair if i < 8*q}
    right = set(pair)-left
    blocks = [left, right] if grouped else [{i} for i in sorted(pair)]
    p = F(1, 3)
    success = {x: F(0) for x in extra}
    for sub in powers(range(len(blocks))):
        w = p**len(sub)*(1-p)**(len(blocks)-len(sub))
        u = set().union(*(blocks[i] for i in sub))
        plus = u | {t for i, t in pair.items() if i not in u}
        minus = (set(pair) | set(pair.values()))-plus
        assert safe(plus) and safe(minus)
        for f in [plus, minus]:
            for x in extra:
                assert price(f, {x}) == price(f & base, {x})+price(f-base, {x})
            assert price(f, set(extra)) == sum(price(f, {x}) for x in extra)
        for x in extra:
            if price(plus, {x}) > price(minus, {x}):
                success[x] += w
        if u in [set(), set(pair)]:
            assert price(plus, set(extra)) == price(minus, set(extra)) == q
        if u == left:
            assert price(plus, set(extra)) == 2*q
            assert safe(minus | set(extra))
    assert all(v >= (1-p)**3*p*p/2 for v in success.values())


def supports():
    # The minimum transversal of a larger family must still lie on the
    # retained blockers if their transversal number is unchanged.
    rows = [edge(0, 1), edge(1, 2), edge(2, 3), frozenset({4})]
    def opt(family):
        valid = [u for u in powers(range(5)) if all(u & e for e in family)]
        return [u for u in valid if len(u) == len(valid[0])]
    for sub in powers(rows):
        if len(opt(sub)[0]) == len(opt(rows)[0]):
            assert all(u <= set().union(*sub) for u in opt(rows))


if __name__ == '__main__':
    supports()
    for q in (1, 2):
        for grouped in (True, False):
            check(q, grouped)
    print("Frozen prices, complementary switches and simultaneous insertions passed")
