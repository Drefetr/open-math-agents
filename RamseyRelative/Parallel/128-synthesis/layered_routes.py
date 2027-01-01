"""LayeredRoutes. Small randomized checks with independent forest optimization."""
from itertools import combinations
from random import Random

from boundary_forests import partitions
from cut_rewiring import powers


def direct(layers, labels, links):
    # Each layer has its own root vertex, followed by its active labels.
    pos = []
    n = 0
    for group in layers:
        pos.append((n, {i: n+1+j for j, i in enumerate(group)}))
        n += len(group)+1
    states = {(tuple(range(n)), 0)}
    for s, steps in zip(labels, links):
        moves = set()
        for root, loc in pos:
            ends = {loc.get(i, root) for i in s}
            moves.update((a, b, 0) for a, b in combinations(ends, 2))
            moves.update((root, b, 1 << x) for b in ends-{root} for x in steps)
        new = states.copy()
        for comp, used in states:
            for a, b, bit in moves:
                if used & bit or comp[a] == comp[b]:
                    continue
                lo, hi = sorted((comp[a], comp[b]))
                new.add((tuple(lo if j == hi else j for j in comp), used | bit))
        states = new
    return min(len(set(c))-len(layers) for c, _ in states)


def check(d, first, labels, links, layers):
    p = min(d)
    cuts = [(parts, z, p*len(parts)+sum(d[i]-p for i in u)-len(z))
            for u in powers(range(len(d))) for raw in partitions(list(u))
            for parts in [tuple(map(set, raw))] for z in powers(range(first))]

    def shortage(a):
        return max(w-sum(any(s & b and (s-b or xs-z) for b in parts)
                         for s, xs in zip(labels, a)) for parts, z, w in cuts)

    k = shortage(links)
    chosen = [s.copy() for s in links]
    for y, xs in enumerate(links):
        for x in sorted(xs):
            chosen[y].remove(x)
            if shortage(chosen) > k:
                chosen[y].add(x)
    assert sum(map(len, chosen)) == len(set().union(*chosen))
    assert all(sum(i in group for group in layers) <= d[i] for i in range(len(d)))
    a, b = direct(layers, labels, links), direct(layers, labels, chosen)
    assert a <= b <= k
    if all(t == p for t in d) and layers == [set(range(len(d)))]*p:
        assert a == b == k


def separators(rng):
    # Blow up an arbitrary small bipartite crossing and enumerate minimum
    # vertex covers. Only a whole class can pay equality at the lex optimum.
    blocks = []
    for _ in range(4):
        start = sum(map(len, blocks))
        blocks.append(set(range(start, start+rng.randint(1, 3))))
    edges = [{x, y} for a in blocks[:2] for b in blocks[2:] if rng.random() < .6
             for x in a for y in b]
    for z in powers(range(sum(map(len, blocks)))):
        if not all(z & e for e in edges):
            continue
        if any(all((z-{x}) & e for e in edges) for x in z):
            continue
        assert all(not b & z or b <= z for b in blocks)
        lost = [len(b) for b in blocks if b <= z]
        if len(lost) >= 2:
            assert tuple(int(len(z) == j) for j in range(1, len(z)+1)) < tuple(
                lost.count(j) for j in range(1, len(z)+1))


if __name__ == "__main__":
    rng = Random(151)
    for _ in range(100):
        n, x, y = rng.randint(1, 3), rng.randint(1, 3), rng.randint(1, 5)
        s = [set(rng.sample(range(n), rng.randint(1, n))) for _ in range(y)]
        a = [set(rng.sample(range(x), rng.randint(0, x))) for _ in range(y)]
        p = rng.randint(1, 2)
        check([p]*n, x, s, a, [set(range(n))]*p)
        d = [rng.randint(1, 3) for i in range(n)]
        layers = [set() for _ in range(4)]
        for i, t in enumerate(d):
            for j in rng.sample(range(4), t):
                layers[j].add(i)
        check(d, x, s, a, [g for g in layers if g])
        separators(rng)
    print("100 uniform packings, 100 variable schedules and 100 separator checks passed.")
