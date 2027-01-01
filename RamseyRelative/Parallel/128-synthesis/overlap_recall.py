"""OverlapRecall. Local witnesses and symbolic construction checks."""
from itertools import product
from math import exp
from record_splits import conflicts, e, safe, rank, subsets, pairs


def local():
    # Verify the fixed-row obstruction using actual external triangles.
    v, x = 6, 7
    b = set(range(6))
    twins = {4, 5}
    g = {e(i, i+1) for i in range(3)} | {e(i, j) for i in twins for j in (0, 3, v)}
    assert len(g) == 9
    tips = set()
    leaves = set()
    for i, edge in enumerate(list(g)):
        tips.add(8+i)
        leaves.add(17+i)
        g.add(e(8+i, 17+i))
        g.update(e(8+i, j) for j in edge)
    vertices = b | tips | leaves | {v, x}
    best = []
    for j in subsets(b):
        bad = conflicts(vertices, g | {e(x, i) for i in j})
        best.append(max(len(s) for s in subsets(b) if safe(s | leaves | {v, x}, bad)))
    assert min(best) == 3
    full = conflicts(vertices, g | {e(x, i) for i in b | {v}})
    for use_v in (False, True):
        fixed = leaves | {x} | ({v} if use_v else set())
        assert max(len(s) for s in subsets(b) if safe(s | fixed, full)) == 3-use_v
    return len(best)


def cycle():
    return {e(i, (i+1) % 5) for i in range(5)}


def counts():
    f = cycle()
    v = set(range(5))
    choices = [a for a in subsets(v) if safe(a, f)]
    assert all(v-a-b for a, b in product(choices, repeat=2))
    assert all(rank(v, f-{edge}) == 3 for edge in f)
    for k in (7, 10, 31, 111):
        d, r = 3*k, 3*k-1
        # Compare all contributions measured below the original cap.
        path_loss = r-17
        assert d == r+1
        assert 20+3*(k-1)+path_loss == 2*r+1
        assert 19+3*(k-1)+path_loss == 2*r
        rows = [{i % 5, (i+2) % 5} for i in range(r)]
        assert all(safe(row, f) for row in rows)
        for a in choices:
            # Unseen selected positions. Every x copy seeing one is absent.
            for missed in subsets(a):
                allowed = sum(not row & missed for row in rows)
                assert allowed <= path_loss+17-len(missed)
        for ordinary in range(1, 12):
            for special in range(3):
                l = ordinary+special
                if l >= 2:
                    loss = ordinary*2*r+path_loss*(special == 2)
                    assert loss >= r*(l-1)
                    assert loss+d+17*(special == 2) >= 2*r*(l-1)+1
    return len(choices)**2


def coverage():
    # Two cycles. All products of maximal independent pairs as rows.
    f = cycle()
    v = set(range(5))
    c = [a for a in subsets(v) if len(a) == 2 and safe(a, f)]
    rows = [a | {5+i for i in b} for a, b in product(c, repeat=2)]
    # Test all deletions for which the correction is not automatic.
    n = 0
    for size in range(4):
        from itertools import combinations
        for omitted in combinations(range(len(rows)), size):
            survivors = [row for i, row in enumerate(rows) if i not in omitted]
            for trace in rows:
                items = list(pairs(trace))+[{x} for x in trace]
                missing = [s for s in items if not any(s <= row for row in survivors)]
                assert any(len(z) <= size and all(z & s for s in missing) for z in subsets(trace))
                n += 1
    return n


def outside():
    # Overlapping external neighbourhoods in a complete bipartite graph.
    for d in range(2, 18):
        p = 1/(8*d)
        j = d//2
        q = (1-p)**d
        failure = (1-q)+q*(1-p*p)**j
        assert failure <= exp(-j*p*p/2)


if __name__ == "__main__":
    outside()
    print("Module subsets, repeated rows, simultaneous coverage:", local(), counts(), coverage())
