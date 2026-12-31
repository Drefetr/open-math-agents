"""Finite local controls for PrescribedBatches.md. No asymptotic tests."""
from fractions import Fraction
from itertools import combinations, product
from cut_rewiring import edge, conflicts, powers


def schedule():
    # All score profiles reachable with a small per-round increment budget.
    budget, q = 3, 7
    states = {(0,)*q}
    for size in range(q, 0, -1):
        next_states = set()
        increments = [inc for inc in product(range(budget+1), repeat=size-1)
                      if sum(inc) <= budget]
        for scores in states:
            for j in range(1, size+1):
                bound = budget*sum(Fraction(1, k) for k in range(j, q))
                assert sum(scores[:j]) <= j*bound
            for inc in increments:
                next_states.add(tuple(sorted((x+y for x, y in zip(scores[1:], inc)),
                                             reverse=True)))
        states = next_states
    assert states == {()}


def triangle(a, b, c):
    return {edge(x, y) for x, y in combinations((a, b, c), 2)}


def reserve(f, blockers):
    return set(f).union(*(p for p in blockers if p & f))


def adaptive():
    # A terminal y belongs to a second blocker {y,z} at the current label.
    i, x, w, y, z, t, a = range(7)
    graph = triangle(i, x, w) | triangle(i, y, z) | triangle(x, y, t)
    graph.add(edge(z, a))
    bad = conflicts(set(range(7)), graph)
    selection = {i, y, t, a}
    assert not any(f <= selection for f in bad)
    blockers = [{x, w}, {y, z}]
    assert all(p | {i} in bad for p in blockers)
    first, second = {x, y, t}, {z, a}
    assert first in bad and second in bad and first.isdisjoint(second)
    assert not (first | blockers[0]).isdisjoint(second | blockers[1])
    assert z in reserve(first, blockers)
    # Both orders of selection must detect the collision.
    assert reserve(first, blockers) & second
    assert reserve(second, blockers) & first


def batches():
    # Two batches with one common source of potential blockers.
    labels = set(range(4))
    groups = [{0, 1}, {2, 3}]
    graph = {edge(0, 40), edge(2, 40)}
    rows = {}
    v = labels | {40}
    for i in labels:
        x, w, z, u, y = range(5+5*i, 10+5*i)
        v.update({x, w, z, u, y})
        graph.update(triangle(i, x, w) | triangle(i, z, u) | triangle(x, z, y))
        rows[i] = ([{x, w}, {z, u}], {x, z, y}, y)
    bad = conflicts(v, graph)
    used = set()
    for batch in groups:
        exterior = {rows[i][2] for i in batch}
        domain = v-labels-used-{y for y in v if any(edge(y, i) in graph for i in batch)}
        assert exterior <= domain
        assert not any(f <= exterior for f in conflicts(domain, {e for e in graph if e <= domain}))
        for part in powers(batch):
            assert ((part | exterior) & labels) == part
            assert not any(f <= part | exterior for f in bad)
        for i in batch:
            blocks, clique, terminal = rows[i]
            assert all(p | {i} in bad for p in blocks)
            assert clique in bad and terminal in exterior
            full = reserve(clique, blocks)
            assert len(full) == 5 and full.isdisjoint(used | labels)
            used.update(full)


if __name__ == "__main__":
    schedule()
    adaptive()
    batches()
    print("Depletion bound, partner collision and prescribed traces passed.")
