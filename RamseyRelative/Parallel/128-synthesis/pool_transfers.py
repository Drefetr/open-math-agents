"""Small lemma checks for PoolTransfers.md, not first-failure examples."""
from itertools import combinations
from cut_rewiring import edge, powers, safe, conflicts, matching


def cycle(n, steps):
    return {edge(i, (i+j) % n) for i in range(n) for j in steps}


def independent(s, g):
    return not any(e <= s for e in g)


def check_returns():
    for n, steps, goal in [(5, [1], 2), (8, [1, 4], 3), (13, [1, 5], 4)]:
        g = cycle(n, steps)
        assert all(len(f) == 2 for f in conflicts(set(range(n)), g))
        assert max(len(s) for s in powers(range(n)) if independent(s, g)) == goal
    # The U side of ErasureRows has exactly the base and the opposite
    # side as neighbours. Use the disjoint-pentagon lower bound only.
    for n in (42, 63):
        assert 2*n+1 <= 2*n+n//2


def check_traces(v, g, prices=False):
    selections = safe(v, g)
    cap = max(map(len, selections))
    tops = [s for s in selections if len(s) == cap]
    bans = conflicts(v, g)
    def neighbours(p):
        return {y for y in v if any(edge(x, y) in g for x in p)}
    def partners(s, y, k):
        return {(x, t) for x in k-y for t in y-s
                if any({x, t} <= f <= s | y for f in bans)}
    checks = partial = forced = robust = batches = 0
    for b in powers(v):
        if not independent(b, g):
            continue
        for s in tops:
            for k in powers(s & b)[1:]:
                receipts = [y for y in tops if y & b and y & b <= k]
                for y in receipts:
                    assert len(matching(partners(s, y, k))) == len(k-y)
                    checks += 1
                    partial += bool(k-y)
                # Test the batch rule with all sites open for substitutes.
                # This checks just the donor, independent of the receiver.
                available = v - b - neighbours(b-k)
                for j in powers(available):
                    if not independent(j, g):
                        continue
                    if any(j.isdisjoint(y) for y in receipts if k <= y):
                        continue
                    if all(len(matching({e for e in partners(s, y, k)
                                         if e[1] not in j})) < len(k-y)
                           for y in receipts if not k <= y):
                        assert independent((b-k) | j, g)
                        assert all(not y.isdisjoint((b-k) | j)
                                   for y in tops if y & b)
                        batches += 1
                if not prices:
                    continue
                m = [0, 2, 5, 8]
                assert len(v)+2 == m[cap]+1
                for p in powers(k)[1:]:
                    if len(p) == cap:
                        continue
                    d = b | neighbours(p)
                    budget = m[cap]-m[cap-len(p)-1]-len(d)-2
                    if budget < 0:
                        continue
                    for z in powers(v-d):
                        if len(z) <= budget:
                            assert any(y & b == p and not y & z for y in tops)
                            forced += 1
                    for x in powers(k-p)[1:]:
                        assert len(neighbours(x)-s-d) >= len(x)+budget
                        robust += 1
    print("matchings, partial, batches, prescribed, robust:",
          checks, partial, batches, forced, robust)
    assert checks and partial and batches
    if prices:
        assert forced and robust


def two_rows():
    v = set(range(7))
    g = {e for e in cycle(8, [1, 4]) if 7 not in e}
    rows = [r for r in powers(v) if independent(r, g)]
    tops = [s for s in rows if len(s) == 3]
    m = [0, 2, 5, 8]
    def near(p):
        return {y for y in v if any(edge(x, y) in g for x in p)}
    moves = forced = both = 0
    for a in rows:
        for b in rows:
            if a & b:
                continue
            for s in tops:
                if a & s:
                    continue
                for x in powers(s)[1:]:
                    ka, kb = a & near(x), b & x
                    new_a, new_b = (a-ka) | x, b-kb
                    assert not new_a & new_b
                    assert independent(new_a, g) and independent(new_b, g)
                    moves += 1
                    both += bool(ka and kb)
                    for f, base, k in [(a, new_a, ka), (b, new_b, kb)]:
                        lost = [y for y in tops if y & f and not y & base]
                        assert all(y & f <= k for y in lost)
                        for p in powers(k)[1:]:
                            if len(p) >= 3:
                                continue
                            d = f | base | near(p)
                            if len(d)+2 <= 8-m[2-len(p)]:
                                assert any(y & f == p for y in lost)
                                forced += 1
    print("two-row moves, both released, forced:", moves, both, forced)
    assert both and forced


if __name__ == "__main__":
    two_rows()
    check_returns()
    check_traces(set(range(7)), {e for e in cycle(8, [1, 4]) if 7 not in e}, True)
    check_traces(set(range(6)), cycle(6, [1]) | {edge(0, 2), edge(3, 5)})
