"""Finite controls for LinearCore.md. No claim of a Ramsey counterexample."""
from fractions import Fraction
from itertools import accumulate
from math import exp, log
from cut_rewiring import edge, conflicts, powers


def prices(v, graph):
    bad = conflicts(v, graph)
    sets = powers(v)
    safe = [a for a in sets if not any(e <= a for e in bad)]
    rank = {a: max(len(t) for t in safe if t <= a) for a in sets}
    trials = 0
    for num in (2, 3, 4, 5):
        w = Fraction(num, 2)
        u = max(sets, key=lambda h: (len(h)-w*rank[h], len(h)))
        assert len(v-u) <= w*(rank[frozenset(v)]-rank[u])
        for left in powers(u):
            assert w*(rank[u]-rank[left]) <= len(u-left)
        for s in safe:
            for y in powers(u-s):
                x = (s | y) & u
                o = u-x
                rows = {i: [e-{i} for e in bad if i in e and e <= o | {i}]
                        for i in s & u}
                covers = {i: min((d for d in powers(o) if all(d & b for b in row)),
                                 key=len) for i, row in rows.items()}
                for chosen in powers(s & u):
                    if any(e <= chosen for e in graph):
                        continue
                    paid = set().union(*(covers[i] for i in chosen))
                    assert w*len(chosen) <= len(x)+len(paid)
                    assert rank[o-paid]+len(chosen) <= rank[u]
                    trials += 1
                for t in (1, 2):
                    reserved, served = set(), set()
                    for i, row in rows.items():
                        batch = []
                        for b in row:
                            if b.isdisjoint(reserved) and all(b.isdisjoint(c) for c in batch):
                                batch.append(b)
                        if len(batch) >= t:
                            served.add(i)
                            reserved.update(*batch[:t])
                    assert len(reserved) <= 2*t*len(s)
                    for chosen in powers((s & u)-served):
                        if not any(e <= chosen for e in graph):
                            assert (w-2*(t-1))*len(chosen) <= len(x)+len(reserved)
    return trials


def two_start_records():
    # Edges from the owner to two starts are bare only if the starts
    # are nonadjacent. Use separate first triangles through the owner.
    owner = 0
    s = {0, 1, 2}
    starts = {3, 4}
    g = {edge(0, x) for x in (3, 4, 5, 6)}
    g |= {edge(3, 5), edge(4, 6), edge(3, 4), edge(1, 3), edge(1, 4)}
    g |= {edge(2, 5), edge(1, 6)}
    bad = conflicts(set(range(7)), g)
    first = {3: edge(3, 5), 4: edge(4, 6)}
    assert all(b | {owner} in bad for b in first.values())
    mixed = [e for e in bad if e <= (s-{owner}) | starts]
    assert mixed == [{1, 3, 4}]
    resources = set(mixed[0]).union(*(first[i] for i in starts))
    assert len(resources) == 5 and not any(e <= resources-s for e in bad)


def scalar():
    n = 1024
    base = [0]+[3+int(i/log(i+exp(4))) for i in range(1, n+1)]
    jumps = base.copy()
    jumps[1] = 2
    for end in (64, 256, 1024):
        width = int(end/log(end))
        jumps[end-width+1:end+1] = base[width:0:-1]
    f = list(accumulate(jumps))
    for i in range(1, n+1):
        assert 2 <= jumps[i] <= i+1
        for j in range(1, min(i, n-i)+1):
            assert f[i+j] >= f[i]+f[j]+1
    for end in (64, 256, 1024):
        for j in range(1, int(end/log(end))+1):
            assert f[end]-f[end-j] == sum(base[1:j+1])


if __name__ == "__main__":
    scalar()
    two_start_records()
    g = {edge(i, (i+1) % 5) for i in range(5)}
    g.update({edge(1, 5), edge(2, 5), edge(0, 6), edge(1, 6)})
    print("Frozen price tests:", prices(set(range(7)), g))
    print("Reservation, mixed record and reversed-block checks passed.")
