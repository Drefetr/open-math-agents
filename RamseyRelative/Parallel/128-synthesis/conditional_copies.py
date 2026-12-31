"""Checks for ConditionalCopies.md. Run with assertions enabled."""
from itertools import combinations
from math import comb
from cut_rewiring import conflicts, safe, rank, edge, powers


def test(v, e, y, seed, cleared, h):
    c = rank(v, e)
    rem = v-y
    old = {z for z in e if z <= rem}
    assert seed in safe(rem, old)
    assert all(not (z & seed) or z & cleared for z in conflicts(rem, old))
    r = rem-seed-cleared
    re = {z for z in old if z <= r}
    assert set(h) <= r
    out = {(x, i) for x in r for i in range(1+h.get(x, 0))}
    oe = {edge(a, b) for a, b in combinations(out, 2) if edge(a[0], b[0]) in re}
    assert len(out) == len(v)-len(y | seed | cleared)+sum(h.values())
    scores = []
    for u in safe(r, re):
        assert u | seed in safe(rem, old)
        d = c-len(seed)-len(u)
        assert d >= 0
        scores.append(sum(h.get(x, 0) for x in u)-d)
    actual = rank(out, oe)
    assert actual == c-len(seed)+max(scores)
    return actual


def records(v, e, cutoff, m):
    sets = safe(v, e)
    assert conflicts(v, e) == e
    seen = {}
    for s in sets:
        region, record = set(v), set()
        while len(region) > cutoff:
            nb = {x: {y for y in region if edge(x, y) in e} for x in region}
            x = max(region, key=lambda i: (len(nb[i]), i))
            region.remove(x)
            if x in s:
                record.add(x)
                region -= nb[x]
        key = frozenset(record)
        assert seen.setdefault(key, region) == region and s-record <= region
    r = max(map(len, seen))
    count = fail = 0
    for sample in map(frozenset, combinations(v, m)):
        hits = sum(key <= sample for key in seen)
        assert hits <= sum(comb(m, i) for i in range(r+1))
        if any(len(s & sample) >= r+2 for s in sets):
            fail += 1
            assert any(key <= sample and len(sample & reg) >= 2 for key, reg in seen.items())
        count += 1
    assert fail/count <= sum(comb(m, i) for i in range(r+1))*comb(m, 2)*(cutoff/(len(v)-r))**2


def mixed_replay():
    # Balanced complete tripartite graph. Use all unspoiled triples when
    # the chosen pivot has enough of them. Stop before the density fails.
    v = set(range(12))
    e = {edge(x, y) for x, y in combinations(v, 2) if x//4 != y//4}
    triples = conflicts(v, e)
    assert all(len(z) == 3 for z in triples)
    D = 4

    def run(selected):
        r, aux, record = set(v), set(), set()
        while r:
            nb = {x: {y for y in r if edge(x, y) in aux} for x in r}
            x = max(r, key=lambda y: (len(nb[y]), y))
            if len(nb[x]) >= D:
                if x in selected:
                    record.add(x)
                    r -= nb[x]
            else:
                live = [z for z in triples if z <= r and not any(f <= z for f in aux)]
                x = max(r, key=lambda y: (sum(y in z for z in live), y))
                pairs = {z-{x} for z in live if x in z}
                if len(pairs) < D*D:
                    break
                if x in selected:
                    record.add(x)
                    aux |= pairs
            r.remove(x)
            aux = {z for z in aux if z <= r}
            assert not any(z <= selected for z in aux)
            assert all(sum(y in z for z in aux) < 2*D for y in r)
        return record, r

    for s in safe(v, e):
        code, rest = run(s)
        assert run(code) == (code, rest) and s-code <= rest
    assert run({11, 7}) == ({11, 7}, set(range(4, 7)) | {8, 9, 10})


if __name__ == "__main__":
    mixed_replay()
    # A triangle cover clears the seed, stripping the remaining edge of its tip.
    v = set(range(6))
    e = {edge(0, i) for i in range(1, 5)} | {edge(1, 2), edge(3, 4)}
    assert test(v, e, set(), {1}, {0}, {3: 1, 4: 1}) == 4
    assert test(v, e, {0}, {1}, {2}, {4: 2}) == 4
    for seed in safe(v, e):
        cleared = set().union(*(z for z in e if z & seed))-seed
        r = v-seed-cleared
        for labels in powers(r):
            test(v, e, set(), seed, cleared, dict.fromkeys(labels, 1))
    for n in (6, 7, 8):
        cycle = {edge(i, (i+1) % n) for i in range(n)}
        records(set(range(n)), cycle, 2, 5)
    print("Conditional ranks, positive blow-ups, tip loss and record replay passed.")
