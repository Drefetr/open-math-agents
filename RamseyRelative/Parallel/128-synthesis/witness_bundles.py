"""Controls for WitnessBundles.md, with no asymptotic or extremality assumptions."""
from itertools import combinations, product
from cut_rewiring import edge, powers, rank


def assign(offers, s):
    assigned = {}
    for root in offers:
        stack = []
        while root not in assigned:
            labels = {root}
            used = set()
            for _, candidate, blocked in stack:
                labels.update(blocked)
                used.update(candidate)
                for i in blocked:
                    used.update(assigned[i])
            nxt = next(((i, e) for i in sorted(labels) for e in offers[i]
                        if not used.intersection(e)), None)
            if nxt is None:
                assert len(used) <= 2*s*(len(labels)-1)
                assert all(used.intersection(e) for i in labels for e in offers[i])
                return None, (labels, used)
            i, e = nxt
            blockers = {j for j in assigned if assigned[j] & e}
            if blockers:
                stack.append((i, e, blockers))
                continue
            while True:
                assigned[i] = e
                if i == root:
                    break
                parent = next(k for k, row in enumerate(stack) if i in row[2])
                stack = stack[:parent+1]
                stack[-1][2].remove(i)
                if stack[-1][2]:
                    break
                i, e, _ = stack.pop()
    assert all(assigned[i] in offers[i] for i in offers)
    assert len(set().union(*assigned.values())) == s*len(offers)
    return assigned, None


def check_assignment():
    # A cover can exist even in a feasible instance. The algorithm may
    # return either certificate. A genuinely impossible family needs a cover.
    pairs = [frozenset(e) for e in combinations(range(4), 2)]
    families = powers(pairs)
    for a, b in product(families, repeat=2):
        chosen, cut = assign({0: a, 1: b}, 2)
        if not any(x.isdisjoint(y) for x in a for y in b):
            assert cut and not chosen
    fixed = {0: [{1, 2}, {3, 4}], 1: [{1, 3}, {2, 4}]}
    assert assign(fixed, 2)[1]
    assert all(set.union(*opts) == {1, 2, 3, 4} for opts in fixed.values())
    # Forced backward replacements of two earlier assignments.
    assert assign({0: [{0}, {1}], 1: [{1}, {2}], 2: [{0}]}, 1)[0] == {
        0: {1}, 1: {2}, 2: {0}}


def fixed_base():
    # A maximum T consists of x_j and z. Each y_j is an ordinary entrant.
    i, z = 0, 1
    xs, ys = {2, 3, 4}, {5, 6, 7}
    v = set(range(8))
    t = xs | {z}
    g = {edge(i, x) for x in xs} | {edge(z, y) for y in ys}
    g.update(edge(x, x+3) for x in xs)
    assert rank(v, g) == len(t) == 4
    s = ys | {i}
    assert not any(e <= s or e <= t for e in g)
    assert all(edge(x, i) in g and edge(x, x+3) in g for x in xs)
    # Unpaid obstruction below order. A three-leaf star has no active
    # occurrence at h=2. Two new copies tie the cap.
    assert rank(xs | {i}, {edge(x, i) for x in xs}) == 3
    assert rank(v-{z, 7}, {edge(x, y) for x in xs for y in (0, 5, 6)}) == 3


def payments():
    # Fixed maximum: enumerate missed points and hits on a single selection.
    for b, p, u, count in product(range(1, 4), range(1, 4), range(3), range(1, 4)):
        h = 2*b
        k = 3*b+p+u-1
        for misses in product(range(k+1), repeat=count):
            d = sum(misses)
            hits = sum(max(0, k-x-p-u-(b-1)) for x in misses)
            assert hits >= h*count-d
    # Moving starts: check the threshold, including a cut hitting both roles.
    for b, a, m in product(range(1, 6), range(1, 6), range(1, 20)):
        h = 8*b
        t = h*a+9*b
        for size in range(4*b*(m-1)+1):
            kept = m-size//(8*b)
            assert h*kept > size
        for lost in range(8*b):
            assert t-lost-(b-1) >= h*a


def deletion():
    for b in range(1, 5):
        for k in range(40):
            l = k//(2*b)
            for m in range(l+1, l+6):
                z = 4*b*(m-1)-2*b*l
                assert 8*b*(m-(k+z)//(8*b)) > z+k
    for l in range(5):
        dummy = [{-2*i-1, -2*i-2} for i in range(l)]
        for m in range(1, 8):
            offers = {i: dummy+([{1, 2}] if i % 2 else []) for i in range(m)}
            chosen, cut = assign(offers, 2)
            if chosen:
                assert sum(min(x) < 0 for x in chosen.values()) <= l
            else:
                labels, cover = cut
                assert len({x for x in cover if x > 0}) <= 4*(len(labels)-1)-2*l


if __name__ == "__main__":
    check_assignment()
    fixed_base()
    payments()
    deletion()
    print("Bundle packing, cover certificates, graph controls and payments passed.")
