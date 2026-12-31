"""Checks for TipAssignment.md. Run with assertions enabled."""
from itertools import combinations
from math import comb
from fractions import Fraction
from cut_rewiring import edge, conflicts
from projection_prices import module, profile
from shore_copies import neighbours


def protected(v, g, a, s, keep):
    bare = {e for e in conflicts(a, {e for e in g if e <= a}) if len(e) == 2}
    h = bare - conflicts(v, g)
    assert not any(e <= keep for e in h)
    out = v | {x+"'" for x in s}
    graph = g | {edge(x+"'", y+"'") for x, y in combinations(s, 2) if edge(x, y) in g}
    for x in v:
        labels = neighbours(g, x) & s
        chosen = set(labels & keep)
        for y in sorted(labels-keep):
            if x in a or not neighbours(h, y) & chosen:
                chosen.add(y)
        graph.update(edge(x, y+"'") for y in chosen)
    bad = conflicts(out, graph)
    assert conflicts(v, g) <= bad
    for p in bare:
        if p <= s:
            assert frozenset(y+"'" for y in p) in bad
    for y in keep:
        assert neighbours(g, y) == neighbours(graph, y+"'") & v
    return out, graph


def matched():
    v, g = module()
    a = set("uv")
    assert profile(v, g, a) == [12, 11, 11, 11]
    for label, expected in (("v", 13), ("u", 12)):
        out, graph = protected(v, g, a, a, {label})
        assert max(profile(out, graph, {"u'", "v'"})) == expected
        if label == "v":
            old = {t for t in v if t[0] in "lxy"}
            assert len(old) == 12 and "u" not in old
            assert not any(p <= old | {"u'"} for p in conflicts(out, graph))
            assert edge("u", "v") in g and "x1" in neighbours(g, "u") & neighbours(g, "v")


def count():
    # Every sample of five from a seven-cycle, varying the
    # competitor requirement. Count outside sets, not bijections.
    a = set(range(7))
    h = {edge(i, (i+1) % 7) for i in a}
    samples = [set(t) for t in combinations(a, 5)]
    for j in [set(), {0}, {0, 2}, {0, 2, 4}]:
        for demand in range(1, len(j)+1):
            candidates = {frozenset().union(*f)-j
                          for f in combinations([e for e in h if len(e & j) == 1], demand)
                          if len(frozenset().union(*f)) == 2*demand}
            actual = sum(j <= s and any(b <= s for b in candidates) for s in samples)
            bound = min(comb(7-len(j), 5-len(j)), len(candidates) *
                        (comb(7-len(j)-demand, 5-len(j)-demand) if len(j)+demand <= 5 else 0))
            assert actual <= bound


def cycle(s):
    n = 12*s
    a = set(range(n))
    tips = {(i, t) for i in a for t in range(3)}
    groups = {i: {(i, t) for t in range(3)} for i in a}
    adj = {edge(i, (i+1) % n) for i in a}
    g = adj.copy()
    for i, t in tips:
        g.update(edge((i, t), z) for z in [i, (i+1) % n, ((i+1) % n, t)])
    old = conflicts(a | tips, g)
    assert len(old) == 6*n and all(len(t) == 3 for t in old)
    for q in range(6*s+1):
        pairs = set(range(0, 3*((q+1)//2), 3))
        take = {i+d for i in pairs for d in (0, 1)} | {(i, t) for i, t in tips if i not in pairs}
        assert not any(t <= take for t in old)
        assert len(take & a) >= q and 3*n+3*s-len(take) == 3*s+(q+1)//2
    pairs = set(range(0, n, 3))
    take = {i+d for i in pairs for d in (0, 1)} | {(i, t) for i, t in tips if i not in pairs}
    assert not any(t <= take for t in old)
    assert len(take)+len(take & a) == 3*n+4*s
    copies = {i+n for i in a}
    skeleton = g | {edge(i+n, j+n) for i, j in adj}
    mandatory = skeleton | {edge(i+n, j) for i in a for j in neighbours(adj, i)}
    assert all((neighbours(g, i) & tips) <= set().union(
        *(neighbours(g, j) for j in neighbours(adj, i))) for i in a)
    choice = tips | set(range(n, 2*n, 2))
    assert not any(p <= choice for p in conflicts(a | tips | copies, mandatory))
    assert len(choice) == 3*n+6*s
    repaired = skeleton | {edge(i+n, x) for i in a for x in groups[i]}
    bad = conflicts(a | tips | copies, repaired)
    assert bad == old | (repaired-g)
    loads = dict.fromkeys(tips, Fraction())
    for i in a:
        for t in range(3):
            p = {(i, t), ((i-1) % n, t)}
            assert p | {i} in old
            for x in p:
                loads[x] += Fraction(1, 3)
    assert all(sum(1-loads[x] for x in groups[i]) == 1 for i in a)


if __name__ == "__main__":
    matched()
    count()
    for s in (1, 2):
        cycle(s)
    print("Protected contacts, competitor counts, cycle ranks and group payments passed.")
