"""Local checks for WholeBlockers.md. No assumptions on Ramsey extremality."""
from itertools import combinations
from cut_rewiring import edge, conflicts, powers, safe
from witness_bundles import assign


def cone_with_leaves(r):
    # Each outside point has a private leaf in S. A matching to the
    # leaves certifies the rank. At the owner only two-outsider pairs work.
    owner = 0
    x = set(range(1, r+1))
    y = {i+r for i in x}
    outside = x | y
    leaves = {i+2*r for i in outside}
    top = leaves | {owner}
    v = top | outside
    g = {edge(owner, i) for i in outside}
    g.update(edge(i, i+r) for i in x)
    g.update(edge(i, i+2*r) for i in outside)
    bad = conflicts(v, g)
    assert all(edge(i, i+2*r) in bad for i in outside)
    assert not any(c <= top or c <= outside for c in bad)
    tests = {c-{owner} for c in bad if owner in c}
    assert tests == {edge(i, i+r) for i in x}
    assert all(row <= outside and len(row) == 2 for row in tests)
    # Ignoring those pairs would permit returning the owner to the
    # whole outside set, creating precisely these original conflicts.
    assert any(c <= outside | {owner} for c in bad)
    for d in powers(outside):
        if not any(c <= (outside-d) | {owner} for c in bad):
            assert len(d) >= r
    offers = {i: [frozenset({j, j+r, j+2*r}) for j in x] for i in range(r)}
    chosen, _ = assign(offers, 3)
    assert chosen and all(any(f <= o and f & leaves for f in bad)
                          for o in chosen.values())
    return v, g, top


def returns(v, g, top):
    # Check the earliest-owner argument including omitted base points,
    # different outside vetoes and recomputed bareness in the remainder.
    bad = conflicts(v, g)
    count = 0
    for allowed in powers(top):
        for outside in powers(v-top):
            covered = set()
            pivots = set()
            for i in sorted(allowed):
                if i in covered:
                    continue
                rows = [c-{i} for c in bad if i in c and c <= allowed | outside]
                used = set()
                for b in sorted(rows, key=lambda b: (len(b), sorted(b))):
                    if b.isdisjoint(used):
                        used.update(b)
                assert all(used & b for b in rows)
                covered.update(used)
                pivots.add(i)
            left = outside-covered
            for selection in safe(left, {e for e in g if e <= left}):
                assert not any(c <= pivots | selection for c in bad)
                count += 1
    return count


def cross_partner():
    # Both starts see both partners at one owner. Second witnesses can
    # consume the other record's partner even with disjoint first pairs.
    owner, x, y, z, w, a, b = range(7)
    g = {edge(owner, j) for j in (x, y, z, w)}
    g.update(edge(i, j) for i in (x, y) for j in (z, w))
    g.update({edge(x, a), edge(w, a), edge(y, b), edge(z, b)})
    bad = conflicts(set(range(7)), g)
    assert not any(c <= {x, y, z, w} for c in bad)
    assert not any(c <= {owner, z, w, a, b} for c in bad)
    first = {x: {x, z}, y: {y, w}}
    second = {x: {x, w, a}, y: {y, z, b}}
    assert all(first[i] | {owner} in bad and second[i] in bad for i in (x, y))
    assert second[x].isdisjoint(second[y])
    assert not (first[x] | second[x]).isdisjoint(first[y] | second[y])
    for hit in powers({x, y, z, w, a, b}):
        if all(hit & (first[i] | second[i]) for i in (x, y)):
            expanded = hit | {i for i in first if hit & first[i]}
            assert len(expanded) <= 2*len(hit)
            assert all(expanded & second[i] for i in second)


if __name__ == "__main__":
    count = returns(*cone_with_leaves(2))
    cone_with_leaves(4)
    # Two-owner triangles can put a later owner on the first cover.
    graph = {edge(0, 1), edge(1, 2), edge(0, 2), edge(2, 3)}
    count += returns(set(range(4)), graph, {0, 1, 3})
    cross_partner()
    print("Returned selections checked:", count)
    print("Two-outsider and cross-partner controls passed.")
