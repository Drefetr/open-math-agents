"""Exact local checks for HubRecords. No asymptotic or Ramsey assumptions."""
from itertools import combinations, product
from sampled_returns import conflicts, safe, subsets

hub = 6
U = set(range(6))
V = set(range(17))
edges = [{hub, i} for i in U] + [{i, (i+1) % 6} for i in U]
for x, a in [(0, 7), (1, 10)]:
    edges += [{x, a}, {x, a+1}, {a, a+1}, {a, a+2}, {a+1, a+2}]
edges += [{2, 13}, {3, 14}, {3, 15}, {14, 15}, {15, 16}]


def neighbours(v):
    return set().union(*(e for e in edges if v in e)) - {v}


def closed(s):
    return s.union(*(neighbours(v) for v in s))


F = conflicts(V, edges)
H0 = V-closed({hub})
assert H0 == V-U-{hub} and safe(U, F)
assert all(sum(e <= set(s) for e in edges) < 6 for s in combinations(V, 4))
assert {14, 15} not in F and {14, 15} in conflicts(H0, edges)
assert max(len(neighbours(x) & U) for x in H0) == 1


def records(x, h):
    for a in neighbours(x) & h:
        if {x, a} in F:
            yield (a,)
    for a, b in combinations(neighbours(x) & h, 2):
        if {a, b} in edges:
            for z in neighbours(a) & neighbours(b) & h:
                assert z not in neighbours(x)
                yield (a, b, z)


def check(h, history):
    used = {x for x, _ in history}
    evidence = set().union(*(set(f) for _, f in history))
    assert len(evidence) == sum(len(f) for _, f in history)
    available = U-used-closed(evidence)
    assert len(U-available) <= 4*len(history)
    choices = []
    for x, f in history:
        if len(f) == 1:
            choices.append([{f[0]}, {x}])
        else:
            a, b, z = f
            choices.append([{a, b}, {x, a, z}, {x, b, z}])
    fh, original = conflicts(h, edges), conflicts(H0, edges)
    survivors = [t for t in subsets(h) if safe(t, fh)]
    for t in survivors:
        base = t.union(*(options[0] for options in choices))
        assert safe(base, original)
        for parts in product(*choices):
            selection = t.union(*parts)
            assert safe(selection, F)
            assert len(selection) == len(t)+sum(map(len, parts))
    paths = 0
    for y in U:
        pool = neighbours(y) & U
        assert all(e not in edges for e in map(set, combinations(pool, 2)))
        live = {x: list(records(x, h)) for x in pool & available}
        free = {x for x in live if not live[x]}
        gain = free.union(*(options[-1] for options in choices))
        assert all(safe(t | gain, F) for t in survivors)
        for x, options in live.items():
            for f in options:
                new_h = h-closed(set(f) | {x})
                assert not new_h & closed(set(f) | {x})
                paths += check(new_h, history+[(x, f)])
    if not paths:
        assert used == {0, 1, 2} and {0, 1} in edges
        return 1
    return paths


if __name__ == "__main__":
    print("All hub schedules, supported spine restorations and simultaneous exchanges:", check(H0, []))
