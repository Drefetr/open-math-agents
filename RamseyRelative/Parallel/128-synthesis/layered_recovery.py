"""Checks for LayeredRecovery.md. Run with assertions enabled."""
from itertools import combinations
from cut_rewiring import powers, edge, safe, rank
from split_neighbourhoods import install


def profile(v, e):
    choices = safe(v, e)
    c = max(map(len, choices))
    deficit = {x: c-max(len(s) for s in choices if x in s) for x in v}
    n = {x: {y for y in v if edge(x, y) in e} for x in v}

    def compatible(row, s):
        if any(f <= row & s for f in e):
            return False
        return all(n[x] & row for x in row & s)

    depth = {}
    for x in v:
        for row in powers(n[x]):
            depth[row] = c-max(len(s) for s in choices if compatible(row, s))
        assert depth[frozenset(n[x])] == deficit[x]
    result = [0]
    for t in range(1, c+1):
        rows = [r for r in depth if depth[r] >= t]
        best = {frozenset(): 0}
        for row in rows:
            for used, count in list(best.items()):
                if not row & used:
                    key = used | row
                    best[key] = max(best.get(key, 0), count+1)
        result.append(max(best.values()))
        for used, count in best.items():
            if any(not used & row for row in rows):
                continue
            for x in v:
                if deficit[x] < t:
                    continue
                row = n[x]-used
                failed = [s for s in choices if c-len(s) < t and compatible(row, s)]
                assert failed
                for s in failed:
                    paid = s & used & n[x]
                    assert (s-paid) | {x} in choices
                    assert len(paid) >= deficit[x]-t+2
            for subset in powers(v):
                w = {x: (x+1)*int(x in subset) for x in v}
                D = max(sum(w[x] for y in n[z] for x in n[y]) for z in v)
                assert sum(w[x]*(deficit[x]-t+2) for x in v if deficit[x] >= t) <= D*count
    return result


def finite_star():
    v = set(range(7))
    e = {edge(0, x) for x in range(1, 7)}
    P = profile(v, e)
    assert P == [0, 6, 3, 2, 1, 1, 0]
    # At t=1 a triangle-free graph of independence one has order <=2.
    # At t=2 and p=3 the pentagon attains five (the neighbourhood or
    # non-neighbours of a vertex rule out six). Other p are at most two.
    def budget(p, b):
        return min(2, p) if b == 1 else (5 if (p, b) == (3, 2) else min(2, p)*b)

    dp = [0]
    for t in range(1, 7):
        dp.append(max([dp[-1]]+[dp[u]+budget(P[t], t-u) for u in range(t)]))
    assert dp[-1] == 9
    rows = [{1, 2}, {3, 4}, {5, 6}, {1, 2, 3}, {4, 5, 6}, set(range(1, 6))]
    colours = [0, 1, 0, 1, 2, 3, 4, 5, 5]
    links = [(i, (i+1) % 5) for i in range(5)]+[(5, 6)]
    out, edges = install(v, e, rows, colours, links)
    assert rank(out, edges) == rank(v, e) == 6
    return dp


if __name__ == "__main__":
    print("Six-leaf profile optimization:", finite_star())
    v = set(range(7))
    cases = [
        {edge(0, j) for j in range(1, 7)} | {edge(1, 2), edge(3, 4)},
        {edge(i, j) for i in range(2) for j in range(2, 7)} | {edge(2, 3), edge(4, 5)},
        {edge(0, j) for j in range(1, 6)} | {edge(j, j+1) for j in range(1, 6)},
    ]
    for e in cases:
        print("Marked profile:", profile(v, e))
    print("Actual output rank, common occupied rows and weighted walk bounds passed.")
