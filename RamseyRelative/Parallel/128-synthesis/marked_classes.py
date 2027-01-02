"""Endpoint-restricted variant of rooted_paths.py and class tie checks."""
from random import Random
from itertools import combinations
from boundary_forests import partitions
from cut_rewiring import powers


def check(p, first, labels, accept):
    links = [set(a) for a in accept]
    # -1 is the root. A link is a possible first step for a colour.
    cuts = [(tuple(map(frozenset,parts)),z)
            for u in powers(range(p)) for parts in partitions(list(u))
            for z in powers(range(first))]
    def slack(active):
        def bill(parts,z):
            def pays(y,s):
                return any(s & b and (s-b or active[y]-z) for b in parts)
            return len(parts)-len(z)-sum(pays(y,s) for y,s in enumerate(labels))
        return max(bill(*c) for c in cuts)
    k = slack(links)
    chosen = [set(xs) for xs in links]
    for y,options in enumerate(links):
        for x in sorted(options):
            chosen[y].remove(x)
            if slack(chosen)>k:
                chosen[y].add(x)
    assert sum(map(len,chosen))==len(set().union(*chosen))

    # Direct dynamic program over forest components and used first steps.
    def direct(active):
        states = {(tuple(range(p+1)),frozenset())}
        for b,xs,options in zip(labels,active,accept):
            moves = [(i,j,frozenset()) for i,j in combinations(b,2)]
            moves += [(i,-1,frozenset({x})) for x in xs for i in options[x]]
            updated = states.copy()
            for groups,used in states:
                for i,j,extra in moves:
                    if groups[i]==groups[j] or used & extra:
                        continue
                    lo,hi = sorted([groups[i],groups[j]])
                    updated.add((tuple(lo if a==hi else a for a in groups),used|extra))
            states = updated
        return min(len(set(g))-1 for g,u in states)
    assert direct(links)==direct(chosen)==k
    return k


def neighbourhoods(vertices, triangles):
    return {x: frozenset(y for T in triangles if x in T for y in T if y != x)
            for x in vertices}


def score(rows):
    from collections import Counter
    counts = Counter(row for row in rows.values() if row)
    return len(counts), sorted(counts.values())


def lifts(rng):
    from itertools import product
    # Blow up actual triangles so the class sizes need not be one.
    tested = 0
    for _ in range(500):
        base = [T for T in combinations(range(6), 3) if rng.random() < .13]
        if not base:
            continue
        parts = [[(i, j) for j in range(rng.randint(1, 3))] for i in range(6)]
        V = set().union(*parts)
        triangles = [U for T in base for U in product(*(parts[i] for i in T))]
        rows = neighbourhoods(V, triangles)
        size = lambda i: list(rows.values()).count(rows[i])
        h = rng.choice(sorted(x for x in V if rows[x]))
        D = {h}
        D.update(rng.sample(sorted(V-{h}), rng.randrange(3)))
        choices = sorted(i for i in V-D if (not rows[i] or size(i) >= size(h))
                         and not (rows[i] & rows[h])-D)
        if len(choices) < len(D):
            continue
        doubled = set(rng.sample(choices, len(D)))
        copies = {x: [(x, j) for j in range(1+(x in doubled))] for x in V-D}
        output = [U for T in triangles if not D.intersection(T)
                  for U in product(*(copies[x] for x in T))]
        new = neighbourhoods(set().union(*copies.values()), output)
        assert len(new) == len(rows) and score(new) < score(rows)
        tested += 1
    assert tested
    return tested


if __name__ == "__main__":
    rng = Random(151)
    assert check(2, 1, [{0, 1}, {0, 1}], [{0: {1}}, {}]) == 0
    partial = 0
    for _ in range(250):
        p, first, n = rng.randint(1, 4), rng.randint(1, 4), rng.randint(1, 6)
        labels = [set(rng.sample(range(p), rng.randint(1, p))) for _ in range(n)]
        accept = [{x: set(rng.sample(sorted(S), rng.randint(1, len(S))))
                   for x in range(first) if rng.random() < .6} for S in labels]
        partial += sum(A != S for S, opts in zip(labels, accept) for A in opts.values())
        check(p, first, labels, accept)
    print("250 forest comparisons,", partial, "restricted incidences,", lifts(rng),
          "class ties checked")
