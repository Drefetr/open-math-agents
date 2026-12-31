"""Finite checks for MaximalLinkTraces.md."""
from fractions import Fraction
from itertools import combinations, permutations, product
from math import factorial
from cut_rewiring import edge, conflicts, maxima, safe


def priority():
    # A cycle makes the incident priorities of distinct list edges overlap.
    edges = [edge(i, (i+1) % 6) for i in range(6)]
    listed = edges[::2]
    def kept(order):
        return {e for e in listed if all(order.index(e) < order.index(f)
                for f in edges if f != e and e & f)}
    counts = 0
    for order in permutations(edges):
        old = kept(order)
        counts += len(old)
        for e in edges:
            new = kept((e,)+tuple(f for f in order if f != e))
            assert len(old ^ new) <= 2
    assert Fraction(counts, factorial(len(edges))) == Fraction(len(listed), 3)


def windmill():
    # Check the rank by actual conflicts on smaller instances.
    for l in range(3, 6):
        x = 2*l
        leaves = set(range(x))
        edges = {edge(i, i+1) for i in range(0, x, 2)}
        edges.update(edge(i, x) for i in leaves)
        tops = maxima(leaves | {x}, edges)
        assert [t for t in tops if 2*l-len(t) < (l-1)/2] == [leaves]
        assert max(len(t) for t in tops if x in t) == l+1

    # Two levels over eight triangles. Check all actual conflicts and then
    # eliminate the disjoint leaf pairs exactly conditional on all sites.
    x = 16
    leaves = set(range(x))
    links = [edge(i, i+1) for i in range(0, x, 2)]
    contacts = {x: leaves}
    for v, colour in enumerate([0, 1, 0, 1, 2], 17):
        contacts[v] = set().union(*links[colour::4])
    for v, colour in enumerate([0, 0, 1, 1], 22):
        contacts[v] = set().union(*links[colour::2])
    template = {edge(17+i, 17+(i+1) % 5) for i in range(5)}
    template.update(edge(i, j) for i in (22, 23) for j in (24, 25))
    actual = set(links) | template | {edge(i, j) for i, row in contacts.items()
                                      for j in row}
    triangles = {e | {i} for i, row in contacts.items() for e in links if e <= row}
    assert conflicts(set(range(26)), actual) == triangles | template
    assert not any(all(edge(u, v) in actual for u, v in combinations(s, 2))
                   for s in combinations(range(26), 4))
    best = max(len(s)+sum(1 if any(e <= contacts[i] for i in s) else 2
                          for e in links) for s in safe(set(contacts), template))
    assert best == 16
    assert len(contacts)-1-(8-1) == 2


def ordered():
    # Model the link step only. On each new set the queried old edges
    # have a common cover. Keep the remaining pairs away from that cover.
    d, r = 64, 4
    older = set()
    for i in range(6):
        matching = {edge(100*i+2*j, 100*i+2*j+1) for j in range(18)}
        selected = set().union(*matching)
        if older:
            selected.update(next(iter(older)))
        allowed = {e for e in older if e <= selected}
        assert len(allowed) < r
        cover = set().union(*allowed)
        remaining = {e for e in matching | allowed if not e & cover}
        assert len(remaining) > d/4-r
        chosen = set(list(remaining)[:d//8])
        ends = set().union(*chosen)
        assert not any(e <= ends for e in older)
        older.update(chosen)
    assert len(older) == 6*(d//8)


def private():
    # Every arm has an external private blocker, and all choices coexist.
    x = 8
    link = set(range(4))
    edges = {edge(i, x) for i in link} | {edge(i, i+4) for i in link}
    traces = [t for t in maxima(set(range(9)), edges) if x not in t]
    B = {0, 1, 2}
    assert len({s & B for s in traces}) == 2**len(B)
    for v in B:
        s = next(t for t in traces if t & B == B-{v})
        assert v+4 in s
        assert {i for i in B if edge(i, v+4) in edges} == {v}


if __name__ == "__main__":
    priority()
    windmill()
    ordered()
    private()
    print("Priority, windmill rank, ordered extraction and private blockers passed.")
