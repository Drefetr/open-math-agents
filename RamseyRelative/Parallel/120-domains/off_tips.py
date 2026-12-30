"""Local checks of OffTips.md. Python 3.10+, no third-party packages."""
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from wing_rules import arcs


def edge(x, y):
    return ''.join(sorted((x, y)))


def pairs(vertices):
    return {edge(x, y) for x, y in combinations(vertices, 2)}


def subsets(vertices):
    for i in range(len(vertices)+1):
        for group in combinations(sorted(vertices), i):
            yield set(group)


def tops(vertices, graph):
    choices = [s for s in subsets(vertices) if not pairs(s) & graph]
    best = max(map(len, choices))
    return [s for s in choices if len(s) == best]


def triangles(vertices, graph):
    return [set(t) for t in combinations(sorted(vertices), 3) if pairs(t) <= graph]


def check():
    # Original dispute ab, outside witness z, two extra contacts c and d.
    u = set("abcdz")
    a = u - {"z"}
    p = {"az", "bz"}
    q = {"ab", "cz", "dz"}
    graph = p | q | {"ad", "bc"}
    link = {"ab"}
    host = graph | {"av", "bv"}
    whole = u | {"v"}
    tri = triangles(whole, host)
    assert {''.join(sorted(t)) for t in tri} == {"abv", "abz", "bcz", "adz"}
    assert set.union(*(pairs(t) for t in tri)) == host  # no bare edges
    assert not any(pairs(t) <= host for t in combinations(whole, 4))
    ambient = max(len(s) for s in subsets(whole) if not any(t <= s for t in tri))
    ranks = [len(tops(u, g)[0]) for g in (p, p | link, q)]
    assert ambient == 4 and ranks == [4, 3, 3]
    print("ambient", ambient, "P, augmented P, second side", *ranks)
    steps = set()
    for t in triangles(u, graph):
        names = sorted(pairs(t))
        one, two = [{i for i, e in enumerate(names) if e in row} for row in (p, q)]
        assert 0 < len(one) < 3 and 0 < len(two) < 3
        steps.update((names[i], names[j]) for i, j in arcs(one, two))
    for center, leaf, extra in (("a", "b", "c"), ("b", "a", "d")):
        b = a - {center}
        assert b in tops(u, p | link) and b in tops(u, q)
        exchanged = (b - {leaf}) | {"z"}
        assert exchanged in tops(u, p | link)
        f, g = edge(leaf, "z"), edge(extra, "z")
        assert ("ab", f) in steps and (f, g) in steps
        assert g in pairs(exchanged) and g not in link
        print("walk", "ab", f, g, "new set", ''.join(sorted(exchanged)))

    # Two distinct tips sharing just the same two P contacts would
    # produce a forbidden independent set of size four after augmentation.
    larger = u | {"w"}
    bad = p | link | {"aw", "bw"}
    assert set("cdwz") in tops(larger, bad)
    print("second confined tip permits", "cdwz")


if __name__ == "__main__":
    check()
