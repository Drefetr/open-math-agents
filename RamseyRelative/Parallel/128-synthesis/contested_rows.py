"""Exact checks for ContestedRows. Run with assertions enabled."""
from fractions import Fraction
from itertools import product, combinations
from cut_rewiring import conflicts, edge, safe


def allocations(rows):
    points = set().union(*rows)
    voters = {v: [i for i, row in enumerate(rows) if v in row] for v in points}
    weight = Fraction(1)
    for votes in voters.values():
        weight /= len(votes)
    for owners in product(*voters.values()):
        kept = [set() for _ in rows]
        for v, i in zip(voters, owners):
            kept[i].add(v)
        yield weight, kept


def long_test():
    # Draw a target row of three disjoint pairs and one competitor.
    # The 31 decoys have distinct private points. Condition on target first.
    target = set(range(6))
    pairs = [edge(i, i+1) for i in range(0, 6, 2)]
    pool = [target, {0, 2, 4}, {1, 3, 5}] + [{i} for i in range(6, 37)]
    mass = Fraction(0)
    for other in pool:
        total = Fraction(0)
        for w, kept in allocations([target, other]):
            total += w
            if not any(b <= kept[0] for b in pairs):
                mass += w/len(pool)
        assert total == 1
    p = Fraction(2, len(pool))
    assert mass == (Fraction(3, 4)**3 + 2*Fraction(1, 2)**3)/len(pool)
    assert mass <= 2*p*Fraction(3, 4)  # t = 2
    return mass


def full_union():
    # Two paired blocks, hence nine synchronized maxima.
    v = set(range(12))
    groups = [set(range(3*i, 3*i+3)) for i in range(4)]
    old = {edge(a, b) for tri in groups for a, b in combinations(tri, 2)}
    bases = [v-{i, i+3, j+6, j+9} for i, j in product(range(3), repeat=2)]
    old_safe = safe(v, old)
    assert max(map(len, old_safe)) == 8 and all(b in old_safe for b in bases)
    assert set().union(*bases) == v
    assert any(all(len(t | b) > 8 for b in bases) for t in old_safe)
    rows = {}
    for x in v:
        tri = groups[x//3]
        twin = x+3 if x//3 % 2 == 0 else x-3
        row = (tri-{x}) | {twin}
        assert all(twin in b or tri-{x} <= b for b in bases)
        rows[x] = row
    assert all(sum(i in row for row in rows.values()) == 3 for i in v)
    checked = 0
    # Delete one old point, possibly a patch point or part of a triangle.
    for deleted in v-{0, 6}:
        h = v-{deleted}
        out = h | {12, 13}
        host = {e for e in old if e <= h}
        graph = host | {edge(12, 13)}
        graph |= {edge(site, u) for site, x in [(12, 0), (13, 6)] for u in rows[x] & h}
        assert (conflicts(h, host) | {edge(12, 13)}) <= conflicts(out, graph)
        assert not any(all(edge(i, j) in graph for i, j in combinations(four, 2))
                       for four in combinations(out, 4))
        for t in safe(out, graph):
            assert all(len(b-t) >= len(t-h) for b in bases)
            checked += 1
    return checked


def tight_cover():
    # A free centre x=0, then two paid sites. All leaf choices are
    # old omissions, and all injections must use distinct other positions.
    from itertools import permutations
    base = set(range(5))
    free = 0
    tested = 0
    for paid in [({1}, {2}), ({1, 2}, {3, 4}), ({1}, {2, 3})]:
        for mask in range(1 << len(base)):
            omitted = {u for u in base if mask >> u & 1}
            for extra in range(3):
                cap = len(base)+extra
                for used in (True, False):
                    j = len(paid)+int(used)
                    if len(base-omitted)+j <= cap:
                        continue
                    if not all(b & omitted for b in paid):
                        continue
                    assert used and free not in omitted and cap == len(base)
                    assert len(omitted) == j-1
                    for size in range(len(omitted)+1):
                        for subset in combinations(omitted, size):
                            assert any(all(u in row for u, row in zip(subset, order))
                                       for order in permutations(paid, size))
                    tested += 1
    assert tested == 7


def return_checks():
    # Two genuine one-point swaps. A spare common tip of the entrants
    # is exactly the obstruction when unused omissions are restored.
    base = {0, 1, 2}
    entrants = {3, 4}
    payments = {3: {0}, 4: {1}}
    for spare in [False, True]:
        graph = {edge(0, 3), edge(1, 4)}
        if spare:
            graph |= {edge(3, 4), edge(2, 3), edge(2, 4)}
        choices = safe(base | entrants, graph)
        assert entrants in choices and base in choices
        for x in entrants:
            assert ((base-payments[x]) | {x}) in choices
        common = {u for u in base if all(edge(x, u) in graph for x in entrants)}
        assert bool(common-{0, 1}) == spare
        assert (({2} | entrants) in choices) == (not spare)
        if not spare:
            cube = [(base-set().union(*(payments[x] for x in sub))) | set(sub)
                    for size in range(3) for sub in combinations(entrants, size)]
            assert len(set(map(frozenset, cube))) == 4
            assert all(t in choices and len(t) == max(map(len, choices)) for t in cube)


def cover_checks():
    # Symbolic proof combines swaps seen in different selections.
    # A matching plus a fixed root realizes the full swap family.
    from math import comb
    width = 5
    base = set(range(width+1))
    root = width
    vertices = set(range(2*width+1))
    old = {edge(i, i+width+1) for i in range(width)}
    choices = safe(vertices, old)
    cube = [u for u in choices if len(u) == len(base)]
    assert len(cube) == 2**width and all(root in u for u in cube)
    for d in (1, 2):
        cap = len(base)+d
        b = d+1
        for other in choices:
            if cap-len(other) >= b:
                continue
            covered = [u for u in cube if len(u | other) <= cap]
            assert all(max(len(u-other), len(other-u)) < b for u in covered)
            assert len(covered) == sum(comb(width, j) for j in range(b))
            assert len(covered) <= sum(comb(len(vertices), j) for j in range(b))**2


def mixed_rows():
    # Overlapping rows. A bare singleton and a triangle pair can each pay.
    v = set(range(7))
    old = {edge(0, 2), edge(1, 2), edge(0, 3), edge(0, 4), edge(3, 4),
           edge(1, 5), edge(1, 6), edge(5, 6)}
    bases = [{2, 3, 4}, {2, 5, 6}, {3, 4, 5, 6}]
    assert all(b in safe(v, old) for b in bases)
    tests = [[{2}, {3, 4}], [{2}, {5, 6}]]
    total = Fraction(0)
    for w, kept in allocations([{2, 3, 4}, {2, 5, 6}]):
        total += w
        winners = [i for i in range(2)
                   if all(any(g <= kept[i] & b for g in tests[i]) for b in bases)]
        assert len(winners) == 1
    assert total == 1


if __name__ == "__main__":
    mixed_rows()
    tight_cover()
    return_checks()
    cover_checks()
    print("Exact conditional loss:", long_test(), "Output selections:", full_union())
