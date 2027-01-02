"""Exact checks of record loss, common support and the four-class control."""
from itertools import product
from sampled_returns import conflicts, safe, subsets

v = set(range(12))
w = set(range(6))
outside = v-w
edges = [set(pair) for pair in [
    (0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (4, 5),
    (0, 6), (1, 7), (4, 9), (5, 10),
    (6, 7), (6, 8), (7, 8), (6, 9), (6, 11), (9, 11),
    (2, 7), (2, 9), (7, 9)]]
frozen = conflicts(v, edges)
base = conflicts(outside, edges)
records = [({0, 1, 2, 3}, 3), ({4, 5}, 1)]


def local_options(record, size):
    return [a for a in subsets(record) if len(a) == size and safe(a, frozen)]


def witnesses(record, g, loss):
    if loss == 0:
        return [set()]
    lists = []
    for a in local_options(record, g-loss+1):
        lists.append([f & outside for f in frozen if f & a and f & outside
                      and f <= a | outside])
    return [set().union(*selection) for selection in product(*lists)]


def supports(s):
    for p in range(4):
        q = s+1-p
        if not 0 <= q <= 1:
            continue
        for a, b in product(witnesses(*records[0], p), witnesses(*records[1], q)):
            x = a | b
            if not safe(x, base):
                continue
            choices = [[z for z in outside-x if e | {z} in base]
                       for e in edges if e <= x]
            for tips in product(*choices):
                if len(x) <= 4*(s+1):
                    yield x, x.union(tips)


def check():
    assert not any(all(e in edges for e in subsets(k) if len(e) == 2)
                   for k in subsets(v) if len(k) == 4)
    menus = [list(supports(s)) for s in range(4)]
    for s, items in enumerate(menus):
        for x, cert in items:
            assert safe(x, conflicts(cert, edges))
            assert s or len(cert) <= 8
    changes = 0
    for y in subsets(outside):
        h = outside-y
        intr = conflicts(h, edges)
        worst = 4
        for t in subsets(h):
            if not safe(t, intr):
                continue
            rank = max(len(a) for a in subsets(w) if safe(a | t, frozen))
            local = sum(max(len(a) for a in subsets(r) if safe(t | a, frozen))
                        for r, _ in records)
            assert rank == local
            worst = min(worst, rank)
        for s, items in enumerate(menus):
            hit = all(y & cert for _, cert in items)
            assert hit == (worst >= 4-s)
            changes += int(hit and any(not (x & y) for x, _ in items))
    assert changes
    print("All 256 deletion/loss tests passed. Support-sensitive decisions:", changes)


def family(t, large):
    # Each occupied exterior class can be filled in full.
    sizes = [large+t, large, large+2*t, large]
    blocks = [{2, 3}, {0}, {1}, set()]
    scores = []
    for chosen in subsets(set(range(4))):
        if {0, 1} <= chosen or {2, 3} <= chosen:
            continue
        available = set(range(4))-set().union(*(blocks[i] for i in chosen))
        gain = max(len(a) for a in subsets(available) if safe(a, frozen))
        scores.append((sum(sizes[i] for i in chosen), t*gain))
    assert max(x for x, _ in scores) == 2*large+3*t
    assert max(x+y for x, y in scores) == 2*large+4*t
    assert min(y for _, y in scores) == t


def sharp(k):
    # Build the exterior explicitly. Removing any one point destroys
    # the sole trace containing all assigned pairs with all supports.
    left, right = set(range(2*k)), set(range(2*k, 4*k))
    spine = left | right
    paid, graph = set(spine), []
    for i in left:
        for j in right:
            tip = len(paid)
            paid.add(tip)
            graph.extend([{i, j}, {i, tip}, {j, tip}])
    required = [{i, i+2*k} for i in left]
    assert set().union(*required) == spine and len(paid) == 4*k+4*k*k
    assert safe(spine, conflicts(paid, graph))
    for gone in paid:
        keep = paid-{gone}
        assert not spine <= keep or not safe(spine, conflicts(keep, graph))


if __name__ == "__main__":
    check()
    for k in (1, 2, 3):
        sharp(k)
    print('Minimal quadratic joint supports passed.')
    for t in (1, 7, 10000):
        family(t, 100*(t+1)**2)
    print("Four-class adaptive return and exact cap drop passed.")
