"""Local checks for RequestExchanges.md. Run with assertions enabled."""
from itertools import combinations
from random import Random
from cut_rewiring import edge, conflicts, powers, safe, matching


def price(sets, a, row):
    # Compute a(S) and exterior deletion cost independently of projections.
    outside = {t for t in sets if not t & (a | row)}
    fillable = [s for s in outside if s | a in sets]
    loss = {}
    for s in outside:
        keep = max(len(u) for u in fillable if u <= s)
        old = max(len(p) for p in powers(a) if s | p in sets)
        loss[s] = len(s) - keep + old - len(a)
    return max(loss.values())


def excess(a, links):
    left = set(a)
    answer = 0
    while left:
        comp = {left.pop()}
        while True:
            new = set().union(*(e for e in links if e & comp))-comp
            if not new:
                break
            left -= new
            comp |= new
        answer += max(0, sum(e <= comp for e in links)-len(comp))
    return answer


def inspect(v, g, a, tally):
    bad = conflicts(v, g)
    sets = set(safe(v, g))
    assert a in sets
    records = [(t & a, min(t-a)) for t in bad if t & a and t-a]
    cross = [edge(i, j) for i, j in combinations(range(len(records)), 2)
             if edge(records[i][1], records[j][1]) in g]
    if len(records) <= 9:
        cover = min((c for c in powers(range(len(records))) if all(c & f for f in cross)),
                    key=len)
        row = {r for i, (_, r) in enumerate(records) if i not in cover}
        packed = max(len(s) for s in powers(cover)
                     if all(not records[i][0] & records[j][0] for i, j in combinations(s, 2)))
        assert price(sets, a, row) <= len(cover)-packed
        tally[0] += 1
    if any(t & a and len(t) == 3 for t in bad):
        return
    w = {r for _, r in records}
    links = [frozenset().union(*(records[i][0] for i in e)) for e in cross]
    best = len(v)
    pair_best = len(v)
    for row in powers(w):
        if any(e <= row for e in g):
            continue
        d = w-row
        p = price(sets, a, row)
        assert p == max(len(s)-len({x for x in a if any(edge(x,y) in g for y in s)})
                        for s in sets if s <= d)
        best = min(p, best)
        if len(a) == 2:
            u, z = a
            if any(edge(u,y) in g and edge(z,y) in g for y in d):
                continue
            i = sum(edge(u,y) in g for y in d)
            j = len(d)-i
            nu = len(matching([e for e in bad if len(e) == 2 and e <= d]))
            pair_best = min(pair_best, max(0, i-1, j-1, i+j-nu-2))
        tally[1] += 1
    assert best <= excess(a, links)
    if len(a) == 2:
        assert best == pair_best
        tally[2] += 1
    k = max(map(len, sets))
    if all(any(len(t) == k and not t & row for t in sets)
           for row in powers(v) if not any(e <= row for e in g)):
        assert k-max(len(t) for t in sets if a <= t) <= best
        tally[3] += 1


def cycle(d, tally):
    groups = [{(i,j) for j in range(n)} for i,n in enumerate((1,d+1,d+1,1,1))]
    v = set().union(*groups)
    g = {edge(x,y) for i in range(5) for x in groups[i] for y in groups[i-1]}
    a = groups[0] | groups[3]
    sets = safe(v,g)
    k = max(map(len, sets))
    assert k-max(len(t) for t in sets if a <= t) == d
    assert all(any(len(t) == k and not t & row for t in sets) for row in sets)
    inspect(v, g, a, tally)


def main():
    rng = Random(151)
    v = set(range(7))
    tally = [0]*4
    for _ in range(320):
        g = {edge(x,y) for x,y in combinations(v,2) if rng.random() < .31}
        if any(sum(e <= set(q) for e in g) == 6 for q in combinations(v,4)):
            continue
        options = [t for t in safe(v,g) if 2 <= len(t) <= 4]
        if options:
            inspect(v, g, rng.choice(options), tally)
    # An outside tip changes selection but not the row graph.
    g = {edge(0,2), edge(1,3), edge(2,3), edge(2,4), edge(3,4)}
    inspect(set(range(5)), g, {0,1}, tally)
    assert {2,3} in safe(set(range(5)), g)
    # Explicitly test the order-free row property and the through-ranks.
    for n, steps in [(5, (1,)), (8, (1,4)), (11, (1,3))]:
        v = set(range(n))
        g = {edge(i,(i+d)%n) for i in v for d in steps}
        sets = safe(v,g)
        k = max(map(len, sets))
        tops = [a for a in sets if len(a) == k]
        assert all(any(not a & r for a in tops) for r in sets)
        for a in sets:
            if 0 in a and len(a) >= 2:
                inspect(v,g,a,tally)
        if n == 8:
            # Three parallel paths do not by themselves prevent extension.
            assert sum(1 for i in v for j in v if {0,i} in g and {i,j} in g and {j,2} in g) == 3
            assert any({0,2} <= a for a in tops)
    for d in (1,2,3):
        cycle(d, tally)
    assert all(tally)
    print('record covers, Hall prices, pair formulas, extension tests:', tally)


if __name__ == '__main__':
    main()
