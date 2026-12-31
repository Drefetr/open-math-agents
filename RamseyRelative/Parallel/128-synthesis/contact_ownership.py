"""Small controls for ContactOwnership.md, with exact event counts."""
from itertools import combinations, product
from math import prod
from cut_rewiring import edge, conflicts, powers, safe
from shore_copies import neighbours


def check(g, labels):
    v, sites = set(range(4)), set(labels)
    q = {edge(4, 5), edge(5, 6)}
    start = {i: neighbours(g, labels[i]) for i in sites}
    drop = {i for i in sites for x in start[i]
            if sum(x in start[j] for j in neighbours(q, i)) > 1}
    sites -= drop
    q = {e for e in q if e <= sites}
    bits = [(x, i, j) for i, j in combinations(sorted(sites), 2)
            if edge(i, j) in q for x in start[i] & start[j]]
    old = conflicts(v, g)
    trials = 0
    for u in safe(v, g):
        events = []
        for word in product((0, 1), repeat=len(bits)):
            row = {i: set(start[i]) for i in sites}
            for (x, i, j), b in zip(bits, word):
                row[(i, j)[b]].remove(x)
            graph = g | q | {edge(i, x) for i in sites for x in row[i]}
            bad = conflicts(v | sites, graph)
            assert old | q <= bad
            active, potential = set(), set()
            for i in sites:
                seen = u & row[i]
                if not any(p <= seen | {labels[i]} for p in old):
                    potential.add(i)
                if (all(neighbours(g, x) & row[i] for x in seen)
                        and not any(p <= seen for p in g)):
                    active.add(i)
            assert active <= potential
            for j in powers(sites):
                exact = not any(p <= u | j for p in bad)
                assert exact == (j <= active and not any(e <= j for e in q))
                if exact:
                    for i in j:
                        for p in old:
                            if labels[i] in p and p-{labels[i]} <= u:
                                assert (p-{labels[i]}) - row[i]
                trials += 1
            events.append(potential)
        for j in powers(sites):
            if len(j) > 1:
                joint = sum(j <= t for t in events)
                assert joint*len(events)**(len(j)-1) <= prod(
                    sum(i in t for t in events) for i in j)
    return trials, len(drop)


def split():
    v = set(range(5))
    g = {edge(0, 1), edge(1, 2), edge(3, 4)}
    assert max(map(len, safe(v, g))) == 3
    for i, j in product((3, 4), repeat=2):
        h = g | {edge(0, i), edge(2, j)}
        assert max(map(len, safe(v, h))) == 2 + (i == j)


if __name__ == "__main__":
    path = {edge(i, i+1) for i in range(3)}
    results = [check(g, dict(zip((4, 5, 6), labels)))
               for g in (path, path | {edge(0, 2)})
               for labels in product(range(4), repeat=3)]
    split()
    assert any(d for _, d in results)
    print("Exact selection tests, deleted sites:", [sum(t) for t in zip(*results)])
