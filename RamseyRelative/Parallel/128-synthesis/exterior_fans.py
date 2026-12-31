"""Finite checks of the local lemmas in ExteriorFans.md, no Ramsey oracle."""
from itertools import combinations
from math import comb
from cut_rewiring import edge, conflicts, powers, safe


def sample_and_return():
    s = set(range(8))
    outside = set(range(8, 14))
    cycle = [edge(i, (i+1) % 8) for i in s]
    g = set(cycle) | {edge(i, x) for i in s for x in (8, 9)}
    g.update([edge(10, 0), edge(10, 1), edge(11, 2),
              edge(12, 3), edge(13, 3), edge(12, 13)])
    bad = conflicts(s | outside, g)
    assert not any(c <= s for c in bad)
    assert not any(all(edge(i, j) in g for i, j in combinations(t, 2))
                   for t in combinations(s | outside, 4))
    tested = 0
    for veto in powers({8, 11, 13}):
        o = outside - veto
        covers = {}
        for i in s:
            rows = [c-{i} for c in bad if i in c and c <= o | {i}]
            covers[i] = min((a for a in powers(o) if all(a & b for b in rows)), key=len)
        for z in powers(o & {9, 10}):
            tips = {e: {x for x in o-z if e | {x} in bad} for e in cycle}
            for j in (set(), set(cycle[::2]), set(cycle[1::2])):
                degree = max(sum(i in e for e in j) for i in s)
                for d in (1, 2, 3):
                    if 2*(2*d-1)*degree > len(s)-1:
                        continue
                    total = sum(len(tips[e]) for e in set(cycle)-j)
                    samples = list(combinations(s, 2*d))
                    valid = []
                    for sample in samples:
                        a = set(sample)
                        hits = [e for e in j if e <= a]
                        if len(hits) > d:
                            continue
                        cost = sum(len(tips[e]) for e in set(cycle)-j if e <= a)
                        valid.append(cost)
                        for e in hits:
                            a.discard(min(e))
                        a = set(sorted(a)[:d])
                        assert len(a) == d and not any(e <= a for e in j)
                        paid = set().union(*(tips[e] for e in cycle if e <= a))
                        assert len(paid) <= cost
                        left = (o-z-paid).difference(*(covers[i] for i in a))
                        for u in safe(left, {e for e in g if e <= left}):
                            assert not any(c <= a | u for c in bad)
                            tested += 1
                    assert 2*len(valid) >= len(samples)
                    assert sum(valid)*comb(len(s), 2) <= 2*len(valid)*comb(2*d, 2)*total
    return tested


def rounds():
    # Two rounds on a cycle. Shared tips and private reserves.
    s = set(range(6))
    edges = [edge(i, (i+1) % 6) for i in s]
    g = set(edges) | {edge(i, x) for i in s for x in (6, 7)}
    for k, e in enumerate(edges):
        g.update(edge(i, x) for i in e for x in (8+2*k, 9+2*k))
    tips = {e: {x for x in range(6, 20) if all(edge(i, x) in g for i in e)}
            for e in edges}
    count = 0
    for offset in range(6):
        for reverse in (True, False):
            used, reserved = set(), set()
            for turn in range(2):
                p = s.copy()
                for e in edges[offset:] + edges[:offset]:
                    fresh = sorted(tips[e]-reserved, reverse=reverse)
                    if e <= p and e not in used and len(fresh) >= 2:
                        p -= e
                        used.add(e)
                        reserved.update(fresh[:2])
                assert len(reserved) == 2*len(used)
                assert all(len(tips[e]-reserved) < 2 for e in set(edges)-used if e <= p)
                assert max(sum(i in e for e in used) for i in s) <= turn+1
                count += 1
            assert len(used) == 6
    return count


def common_selection(stall):
    f, g = 2, 2
    groups = [set(range(10*i, 10*i+10)) for i in range(10)]
    # Complete bipartite contacts from the first group force the restart.
    graph = {edge(x, y) for x in groups[0] for y in range(10, 100)} if stall else set()
    chosen = set()
    for i, group in enumerate(groups):
        available = [x for x in group if all(edge(x, y) not in graph for y in chosen)]
        if len(available) < g:
            continue
        chosen.update(available[:g])
        if len(chosen) == f*g:
            break
    assert (len(chosen) < f*g) == stall
    if stall:
        witness = {y: [] for y in chosen}
        for group in groups[1:]:
            for y in chosen:
                seen = [x for x in group if edge(x, y) in graph]
                if len(seen) >= g:
                    witness[y].append(seen[:g])
                    break
        rows = max(witness.values(), key=len)
        chosen = set().union(*rows[:f])
    assert sum(len(group & chosen) == g for group in groups) == f
    assert not any(e <= chosen for e in graph)


if __name__ == "__main__":
    common_selection(False)
    common_selection(True)
    print("Safe returns:", sample_and_return(), "reservation rounds:", rounds())
