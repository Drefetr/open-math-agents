"""Local controls for LabelReturns.md. Run with assertions enabled."""
from itertools import combinations, product
from cut_rewiring import conflicts, edge, powers
from shore_copies import neighbours


def fan(n):
    # Site I loses x to L. Each selected leaf keeps x.
    # Private old tips maintain all selected supported edges.
    old = {"i", "l", "x"}
    labels = {"I": "i", "L": "l"}
    g = {edge("i", "x"), edge("l", "x")}
    leaves = set()
    for j in range(n):
        y, a, b = ("y"+str(j), "a"+str(j), "b"+str(j))
        old.update([y, a, b])
        labels[j] = y
        leaves.add(j)
        for u, v, w in [("i", y, a), ("x", y, b)]:
            g.update(edge(*p) for p in combinations((u, v, w), 2))
    sites = set(labels)
    q = {edge("I", "L")}
    rows = {i: neighbours(g, labels[i]) for i in sites}
    rows["I"].remove("x")
    graph = g | q | {edge(i, z) for i in sites for z in rows[i]} | {
        edge(i, j) for i, j in combinations(sites, 2)
        if edge(labels[i], labels[j]) in g}
    bad = conflicts(old | sites, graph)
    assert q <= bad
    assert all(any(edge(*p) not in graph for p in combinations(t, 2))
               for t in combinations(old | sites, 4))
    def safe(t):
        return not any(p <= t for p in bad)
    chosen = leaves | {"I", "x"}
    assert safe(chosen) and safe({"x", "i"})
    arcs = {h for h in leaves if "x" in rows[h] and edge("i", labels[h]) in g}
    assert arcs == leaves
    for delete in powers(leaves | {"I"}):
        assert safe((chosen-delete) | {"i"}) == (arcs <= delete)
    assert any(safe(chosen-{h} | {"i"}) for h in leaves | {"I"}) == (n == 1)
    print("Local insertion cost:", n)


def double_demand(left, right):
    # A single common x with two disjoint label stars in its link.
    sides = {"a": set(range(left)), "b": set(range(left, left+right))}
    lab = set(sides) | set.union(*sides.values())
    g = {edge("x", i) for i in lab} | {
        edge(i, h) for i in sides for h in sides[i]}
    required_choices = []
    for f, t in product([None, *sides["a"]], [None, *sides["b"]]):
        ha, hb = (neighbours(g, i) & lab for i in ("a", "b"))
        clause_ok = all(f == u or t == v for u, v in product(ha, hb))
        feasible = any(all(not (neighbours(g, i) & lab - {permit})
                           for i, permit in (("a", f), ("b", t)) if i != owner)
                       for owner in sides)
        assert clause_ok == feasible
        required_choices.append(feasible)
    assert any(required_choices) == (min(left, right) <= 1)
    print("Two demands, payment:", left, right, int(not any(required_choices)))


if __name__ == "__main__":
    for n in (1, 2, 3):
        fan(n)
    double_demand(1, 3)
    double_demand(2, 2)
