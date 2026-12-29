"""Local checks for 81. No graph existence assumption enters the results."""
from itertools import combinations


def pairs(order):
    return {frozenset(edge) for edge in zip(order, order[1:])}


def shore(vertices, edges, mate):
    choices = (set(c) for k in range(1, len(vertices) + 1)
               for c in combinations(vertices, k) if mate in c)
    found, = (c for c in choices if all(len(e & c) == 1 for e in edges))
    return found


def cycle_checks():
    # q = 0. The remaining order is a,l,n,t. Test every mate placement.
    ring = pairs([0, 1, 2, 3, 4, 0])
    vertices = set(range(5))
    for mate in range(1, 5):
        chosen = shore(vertices - {0}, {e for e in ring if 0 not in e}, mate)
        left, = [e for e in ring if not e & chosen]
        assert 0 in left and any({mate, v} in ring for v in left)
        cuts = [f for f in ring if 0 in shore(vertices, ring - {f}, mate)]
        assert len(cuts) == (1 if {mate, 0} in ring else 3)
    print("four mate placements and twenty cuts checked")


def mask_checks():
    # Direct incidence counting, independent of the Lean case proof.
    for size in (4, 5):
        path = list(range(size))
        edges = pairs(path if size == 4 else path + [0])
        for k in range(size + 1):
            for selected in combinations(path, k):
                cost = max(k - 1, 0)
                hits = sum(e.issubset(selected) for e in edges)
                assert hits <= cost or (size == k == 5 and hits == 5)
                assert 4 * hits <= 5 * cost
    print("sixteen path masks and thirty-two cycle masks checked")


def link_checks():
    # Uncovered edges in the actual orientation of each five-cycle.
    for rim, tests in (("xcyde", {"cd": "xe", "ce": "yd", "xd": "cy",
                                 "ye": "cx", "xy": "de"}),
                       ("rcude", {"rd": "cu", "cd": "er"})):
        edges = pairs(rim + rim[0])
        for row, sole in tests.items():
            assert frozenset(row) not in edges
            assert {e for e in edges if e.isdisjoint(row)} == {frozenset(sole)}
    print("seven labelled sole-blocker tests checked")


if __name__ == "__main__":
    cycle_checks()
    mask_checks()
    link_checks()
