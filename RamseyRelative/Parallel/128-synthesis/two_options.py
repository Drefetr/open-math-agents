"""Finite checks for TwoOptions. No search over Ramsey orders."""
from itertools import combinations, product
from random import Random
from record_splits import e, pairs, safe, subsets, conflicts
from routed_labels import verify
from branch_returns import add

rng = Random(151)


def choose(options, labels, forbidden):
    return next((set(s) for s in product(*(options[i] for i in labels))
                 if safe(set(s), forbidden)), None)


def failures():
    count = 0
    for r in range(2, 7):
        options = {i: [2*i, 2*i+1] for i in range(r)}
        for _ in range(75):
            f = {a for a in pairs(range(2*r)) if rng.random() < .28}
            if choose(options, options, f) is not None:
                continue
            core = set(options)
            for i in list(core):
                if choose(options, core-{i}, f) is None:
                    core.remove(i)
            vertices = set().union(*(options[i] for i in core))
            edges = {a for a in f if a <= vertices and len({x//2 for x in a}) == 2}
            assert set().union(*edges) == vertices
            part = {i: i for i in vertices}
            forest = []
            for a in edges:
                x, y = (part[i] for i in a)
                if x != y:
                    part = {i: x if k == y else k for i, k in part.items()}
                    forest.append(a)
            assert len(forest) >= len(core)
            count += 1
    assert count
    return count


def templates():
    # Five abstract labels in the even-subset graph.
    points = {i for i in range(32) if i.bit_count() % 2 == 0}
    g = {c for c in pairs(points) if (min(c)^max(c)).bit_count() == 4}
    l = {0, 3, 5, 9, 17}
    assert conflicts(points, g) == g and safe(l, g)
    raw = {v: {i for i in l if e(v, i) in g} for v in points-l}
    assert verify(raw, {a for a in g if not a & l}, {i: {i} for i in l})
    count = changed = 0
    for _ in range(30):
        permutation = rng.sample(range(10), 10)
        options = {i: permutation[2*j:2*j+2] for j, i in enumerate(sorted(l))}
        f = {c for c in pairs(range(10)) if rng.random() < .24}
        req = {}
        for v, ask in raw.items():
            selected = choose(options, ask, f)
            if selected is not None:
                req[v] = selected
        used = set().union(*req.values())
        changed += any(set(pair) <= used for pair in options.values())
        names = dict(zip(req, range(len(req))))
        graph = {frozenset(names[i] for i in a) for a in g if a <= set(req)}
        req = {names[v]: s for v, s in req.items()}
        rows = {i: {i} for i in range(13)}
        add(req, graph, rows, 0, 10)
        add(req, graph, rows, 10, 11)
        add(req, graph, rows, 3, 12)
        count += verify(req, graph, rows)
    assert changed
    return count, changed


def pack():
    # Three trees, each with a child. Each demand may also be skipped.
    # Compute all optimum port sets directly before packing root paths.
    roots = [{0, 1}, {2, 3}, {4, 5}]
    child = [{6}, {7}, {8}]
    ports = set(range(9))
    rerouted = 0
    for _ in range(90):
        lists = [{e(x, y) for x in a for y in b if rng.random() < .7}
                 for a, b in zip(roots, child)]
        routes = [frozenset().union(*opt) for opt in
                  product(*(list(o) if o else [set()] for o in lists))]
        best = len(routes[0])//2
        core = {(i, j): {e(x, y) for x in roots[i] for y in roots[j]
                         if rng.random() < .45}
                for i, j in combinations(range(3), 2)}
        used, packed = set(), set()
        for key, edges in core.items():
            for a in edges:
                if a & used:
                    continue
                survivors = [r for r in routes if not a & r]
                if survivors:
                    rerouted += a.isdisjoint(routes[0]) is False
                    routes = survivors
                    used |= a
                    packed.add(key)
                    break
        essential = set.intersection(*map(set, routes)) & set().union(*roots)
        def blocked(d):
            return sum(all(a & d for a in o) for o in lists)
        target = len(used)-len(lists)+best
        cuts = [d for d in subsets(ports) if used <= d]
        assert min(len(d)-blocked(d) for d in cuts) == target
        d = next(d for d in cuts if essential <= d and len(d)-blocked(d) == target)
        assert all(a & d for key, edges in core.items() if key not in packed for a in edges)
    assert rerouted
    return rerouted


if __name__ == "__main__":
    print("minimal failures with forests:", failures())
    print("independent selections, templates using both options:", templates())
    print("steps displacing the first optimum:", pack())
