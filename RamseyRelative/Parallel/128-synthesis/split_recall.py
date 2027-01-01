"""SplitRecall checks. Small graphs and algebra, no external packages."""
from itertools import product
from record_splits import conflicts, e, pairs, rank, safe, subsets
from recalled_packets import packet


def cycle_test():
    # Common gate edge, two labels, pentagon and its surviving centre.
    cycle = set(range(5))
    labels = {6, 7}
    gate = {8, 9}
    ext = cycle | {5} | gate
    g = {e(i, (i+1) % 5) for i in cycle} | {e(i, 5) for i in cycle}
    g.add(e(8, 9))
    g.update(e(i, x) for i in cycle | gate for x in labels)
    before = conflicts(ext | labels, g)
    after = conflicts(ext, g)
    assert e(8, 9) in after-before
    # Template of four edges. One copy of each label at each anchor.
    rows = [{0, 2}, {0, 2}, {1, 3}, {1, 3}]
    copies = {(x, a) for x in labels for a in range(4)}
    sites = {('f', a) for a in range(4)}
    out = {edge for edge in g if edge <= ext}
    for x, a in copies:
        out.update(e((x, a), v) for v in rows[a] | {('f', a)})
    final = conflicts(ext | copies | sites, out)
    assert {c for c in final if len(c) == 3} == {c for c in after if len(c) == 3}
    assert e(8, 9) in final
    # Test the correction on every pair of nonempty selected anchor subsets.
    total = positive = 0
    for u in subsets(ext):
        if not safe(u, after):
            continue
        choices = [a for a in subsets(range(4)) if a and all(not u & rows[i] for i in a)]
        for a, b in product(choices, repeat=2):
            cost = int(bool(u & {4}) and not safe(u | labels, before))
            corrected = u-{4} if cost else u
            assert safe(corrected | labels, before)
            assert cost <= 4-len(a)-len(b)+len(a | b)
            positive += cost
            total += 1
    assert positive
    return total, positive


def joint():
    total = 0
    for r in range(1, 11):
        for l in range(2, 6):
            for c in product(range(1, r+1), repeat=l):
                # b can be any attainable used-anchor count. Test worst b.
                b = max(c)
                assert sum(r-x for x in c) <= 2*(r*(l-1)-sum(c)+b)
                total += 1
    return total


def gain():
    # Four packets, two recalled with two anchors each. Independent path
    # choices are optimized exactly. The gates lose all support on recall.
    m, j, k = 3, 4, 2
    base = 2*m*k*j
    traces = packet(m, k-1, [1]*m)
    assert max(traces.values()) == base//j+1
    old = max(base+2*j, j*max(traces.values())+j)
    aux = packet(m, k-1, [0]*m)
    choices = subsets(range(m))
    best = 0
    # Each nonempty anchor uses a subset of its copies. Empty anchors
    # take their opposite template site. Solve the two groups separately.
    for a, b in product(choices, repeat=2):
        best = max(best, aux[a | b]+max(1, len(a))+max(1, len(b)))
    new = j+2*best+2*(base//j)
    assert new == old
    assert 2*k*m+j-j*m == j
    return j


if __name__ == "__main__":
    print("Two-label traces and nonzero corrections:", cycle_test())
    print("Joint slack tests:", joint())
    print("Net gain with disjoint-edge template:", gain())
