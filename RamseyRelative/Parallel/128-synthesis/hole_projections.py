"""Conditional original-cap filter for blocked holes on a common wiring.

Vertices are hashable labels, graph edges are frozensets, and contacts are
ordered (A, B) pairs. This reference checker is intended for small regressions.
"""
from dataclasses import dataclass
from itertools import combinations, product
from cut_rewiring import conflicts, edge


@dataclass
class Projection:
    endpoints: frozenset
    slack: int
    sources: dict
    singletons: frozenset
    violation: object  # original safe (cap+1)-set or None


def project(u, v, blockers, original_bans, cap):
    """Use a covering family of blockers and conflicts frozen on the full G."""
    hole = frozenset(u | v)
    z = frozenset(x for cell in blockers for x in cell if x in hole)
    fixed = hole - z
    slack = cap - len(fixed)
    sources = {}
    for f in original_bans:
        if f <= hole:
            if not (f & u and f & v and f & z):
                raise ValueError("Invalid shore selection or uncovered conflict")
            sources.setdefault(f & z, set()).add(f)
    h = frozenset(x for x in z if frozenset({x}) in sources)
    free = z-h
    violation = None
    if slack < 0:
        violation = frozenset(list(fixed)[:cap+1])
    else:
        # At s=0 this tests singleton witnesses, at s=1 actual projected
        # pairs. A triangle with all three endpoints in Z is not a pair.
        for choice in combinations(free, slack+1):
            keep = frozenset(choice)
            if not any(p <= keep for p in sources):
                violation = fixed | keep
                break
    if violation is not None:
        assert len(violation) == cap+1
        assert not any(f <= violation for f in original_bans)
    return Projection(z, slack, sources, h, violation)


def check_wiring(a, b, graph, contacts, cap, holes):
    """Check all supplied positive holes, returning one indexed report per hole."""
    if a & b or any(x not in a or y not in b for x, y in contacts):
        raise ValueError("Contacts must cross disjoint shores in the given order")
    def clash(i, j):
        x, y = i
        s, t = j
        return (x == s and edge(y, t) in graph) or (y == t and edge(x, s) in graph)

    if any(clash(i, j) for i, j in combinations(contacts, 2)):
        raise ValueError("Illegal contact wiring")
    bans = conflicts(a | b, graph)
    shore_bans = conflicts(a, {e for e in graph if e <= a}) | conflicts(
        b, {e for e in graph if e <= b})
    reports = []
    for u, v in holes:
        if not (u and v and u <= a and v <= b and len(u)+len(v) > cap):
            raise ValueError("Expected a positive hole on these shores")
        if any(f <= u or f <= v for f in shore_bans):
            raise ValueError("Selections must be intrinsically safe in their shores")
        blockers = set()
        for cell in product(u, v):
            hits = {p for p in contacts if clash(cell, p)}
            if not hits:
                raise ValueError("Unblocked cell")
            blockers.update(hits)
        reports.append(project(u, v, blockers, bans, cap))
    return reports


def controls():
    # Same graph and wiring, two holes. Only the first sees the original bare 01.
    a, b = {0}, {1, 2, 3, 4}
    g = {edge(0, 1), edge(1, 2), edge(2, 3), edge(2, 4)}
    f = {(0, 2)}
    left, right = check_wiring(a, b, g, f, 2, [(a, {1, 3}), (a, {3, 4})])
    assert left.slack == right.slack == 0
    assert left.singletons == a and left.violation is None
    assert right.violation == {0, 3, 4}
    # The old contact 01 loses its bare status via a tip outside the hole.
    graph = g | {edge(0, 5), edge(1, 5)}
    report, = check_wiring(a, b | {5}, graph, f, 2, [(a, {1, 3})])
    assert report.violation == {0, 1, 3}
    # The sole singleton source is a triangle. Two new contacts at 0 block
    # the hole. This is a conditional test, not an assertion about global cap.
    graph = {edge(x, y) for x, y in [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (1, 4)]}
    report, = check_wiring(a, b, graph, {(0, 3), (0, 4)}, 2, [(a, {1, 2})])
    assert report.singletons == a and report.sources[frozenset(a)] == {frozenset({0, 1, 2})}
    # Slack one. Two inside blocker endpoints need an actual projected pair.
    a, b = {0, 1, 5}, {2, 3, 4}
    f = {(0, 3), (1, 4)}
    inside = {edge(2, 3), edge(2, 4), edge(0, 1), edge(0, 5), edge(1, 5)}
    graph = inside | {edge(0, 2), edge(1, 2)}
    report, = check_wiring(a, b, graph, f, 2, [({0, 1}, {2})])
    assert report.slack == 1 and not report.singletons and report.violation is None
    assert report.sources[edge(0, 1)] == {frozenset({0, 1, 2})}
    # The pair 01 remains adjacent but no longer has a source inside the hole.
    report, = check_wiring(a, b, inside, f, 2, [({0, 1}, {2})])
    assert report.violation == {0, 1, 2}
    print("common wiring, frozen tip, multiple blocker and projected pair controls passed")


if __name__ == "__main__":
    controls()
