"""Finite checks for ExpandingTriples.md. Run with assertions enabled."""
from itertools import combinations
from cut_rewiring import edge, safe, conflicts


def check_projection(v, e, weights):
    points = {(x, i) for x in v for i in range(weights.get(x, 0)+1)}
    edges = {edge(a, b) for a, b in combinations(points, 2)
             if edge(a[0], b[0]) in e}
    bad = conflicts(v, e)
    assert conflicts(points, edges) == {
        frozenset(t) for size in (2, 3) for t in combinations(points, size)
        if len({x for x, _ in t}) == size and frozenset(x for x, _ in t) in bad}
    result = max(len(s)+sum(weights.get(x, 0) for x in s) for s in safe(v, e))
    if len(points) <= 13:
        assert result == max(map(len, safe(points, edges)))
    return result


def control(d, triangle, shared):
    centres = {0, 1, 2}
    e = {edge(0, 1), edge(1, 2)}
    if triangle:
        e.add(edge(0, 2))
    for x in centres:
        for i in range(d+1):
            y = 0 if shared and x == 2 and i == 0 else x
            e.add(edge(x, 3+y*(d+1)+i))
    v = set().union(*e)
    cap = len(v)-3
    choices = safe(v, e)
    assert max(map(len, choices)) == cap
    for x in v:
        assert cap-max(len(s) for s in choices if x in s) == (d if x in centres else 0)
    pairs = {edge(x, y) for s in choices if d <= cap-len(s) < 2*d
             for x, y in combinations(s & centres, 2)}
    assert pairs == ({edge(0, 2)} if shared else set())
    assert check_projection(v, e, {0: d, 1: d, 2: d-1}) == cap
    assert check_projection(v, e, dict.fromkeys(centres, d)) == cap+int(shared)


if __name__ == "__main__":
    for a in range(21):
        for b in range(a, 21):
            for c in range(b, 21):
                t = min(a, b//2)
                w = (t, t, c-t)
                for size in (1, 2):
                    for subset in combinations(range(3), size):
                        assert sum(w[i] for i in subset) <= max((a, b, c)[i] for i in subset)
    for k in range(1, 101):
        for d in range(1, k+1):
            a, r = divmod(k+1, 3*d)
            weights = [d]*(k//d)+[k % d+1]
            assert len(weights) == (k+d)//d and sum(weights) == k+1
            assert sum(sum(sorted(weights[i:i+3])[-2:]) for i in range(0, len(weights), 3)) == 2*d*a+min(r, 2*d)
    for d in (1, 2, 3):
        control(d, True, False)
        control(d, False, False)
        control(d, False, True)
    # Removing the only tip makes the surviving pair bare.
    triangle = {edge(*p) for p in combinations(range(3), 2)}
    assert check_projection(set(range(3)), triangle, {0: 1, 1: 1}) == 4
    assert check_projection({0, 1}, {e for e in triangle if 2 not in e}, {0: 1, 1: 1}) == 2
    print("Triple budgets, projection, tip loss and nine recovery controls passed.")
