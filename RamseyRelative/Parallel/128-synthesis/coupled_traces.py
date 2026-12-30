"""Finite checks for CoupledTraces.md. Run with assertions enabled."""
from itertools import combinations, product

from boundary_gain import conflicts, points, subsets, rank_function


def records(t, edges, vertices):
    links = [e for e in edges if t & e == e]
    choices = [[v for v in points(vertices ^ t)
                if all(v | x in edges for x in points(e))] for e in links]
    for tips in product(*choices):
        costs = {x: 1 for x in points(t)}
        for v in set(tips):
            assigned = [e for e, tip in zip(links, tips) if tip == v]
            costs[v] = min(j.bit_count() for j in subsets(t) if all(j & e for e in assigned))
        yield sum(costs), costs


def check():
    v = 15
    pairs = list(map(sum, combinations(points(v), 2)))
    tables = weights = colour_tests = 0
    for mask in range((1 << len(pairs))-1):
        edges = {e for i, e in enumerate(pairs) if mask >> i & 1}
        forbidden = conflicts(v, edges)
        safe = {t for t in subsets(v) if not any(t & f == f for f in forbidden)}
        cap = max(map(int.bit_count, safe))
        rec = {t: list(records(t, edges, v)) for t in safe}
        live = {}
        for y in subsets(v):
            remaining = v ^ y
            actual = conflicts(remaining, edges)
            rank = rank_function(actual)
            live[y] = {t for t in subsets(remaining) if rank(t) == t.bit_count()}
            assert live[y] == {t for t in safe if any(not u & y for u, _ in rec[t])}
            for t in safe:
                for _, costs in rec[t]:
                    weights += 1
                    assert rank(t & remaining) >= t.bit_count() - sum(
                        c for x, c in costs.items() if x & y)
            exposed = set(actual) - set(forbidden)
            for r in subsets(v):
                maximal = [s for s in subsets(r) if s in safe
                           and all(s | x not in safe for x in points(r ^ s))]
                for b in live[y]:
                    if b & r:
                        continue
                    tables += 1
                    best = 0
                    for s in maximal:
                        cuts = [f & s for f in set(forbidden) | exposed
                                if f & (s | b) == f]
                        cuts.extend(points(s & y))
                        hit = min(j.bit_count() for j in subsets(s) if all(j & c for c in cuts))
                        best = max(best, s.bit_count()-hit)
                    assert best == max(t.bit_count() for t in subsets(r) if t | b in live[y])

        for depth in range(1, cap+1):
            floor = cap-depth
            traces = [t for t in safe if t.bit_count() > floor]
            for k in range(depth+1):
                # Compress a record family by its union of supports. A union
                # U contains an obstruction iff no assignment meets all records in U.
                label_sets = []
                for values in product(range(k+1), repeat=v.bit_count()):
                    labelled = sum(x for x, val in zip(points(v), values) if val)
                    if any(e & labelled == e for e in edges):
                        continue
                    label_sets.append([sum(x for x, val in zip(points(v), values) if val == i)
                                       for i in range(1, k+1)])
                def possible(demands):
                    return any(all(sum(bool(c & t) for c in lab) >= t.bit_count()-floor
                                   for t in demands) for lab in label_sets)
                incompatible = {u for u in subsets(v)
                                if not possible([t for t in traces
                                                 if any(a & u == a for a, _ in rec[t])])}
                cores = {u for u in incompatible if all(u ^ x not in incompatible for x in points(u))}
                for y in subsets(v):
                    colour_tests += 1
                    direct = possible([t for t in live[y] if t.bit_count() > floor])
                    assert direct == all(u & y for u in cores)
    print(tables, "completion tests,", weights, "record cost tests,", colour_tests, "core tests")


def check_compression():
    count = 0
    v = 15
    pairs = list(map(sum, combinations(points(v), 2)))
    for mask in range((1 << len(pairs))-1):
        edges = {e for i, e in enumerate(pairs) if mask >> i & 1}
        forbidden = conflicts(v, edges)
        rank = rank_function(forbidden)
        maximal = [t for t in subsets(v) if rank(t) == t.bit_count()
                   and all(rank(t | x) == rank(t) for x in points(v ^ t))]
        for y in subsets(v):
            current = conflicts(v ^ y, edges)
            active = rank_function(current)
            for t in maximal:
                w = t & ~y
                bare = [f for f in current if f & w == f]
                for row in subsets(w):
                    if any(e & row == e for e in edges):
                        continue
                    for first in subsets(row):
                        second = row ^ first
                        aug = bare + [x | 16 for x in points(first)] + [x | 32 for x in points(second)]
                        vc = min(j.bit_count() for j in subsets(w | 48) if all(j & f for f in aug))
                        best = max(u.bit_count()-bool(u & first)-bool(u & second)
                                   for u in subsets(w) if active(u) == u.bit_count())
                        assert vc == w.bit_count() - best
                        count += 1
    print(count, "maximal-selection vertex-cover tests")


def check_blocks():
    for t in range(3, 8):
        x = [0] + [1 << i for i in range(t)]
        a = [1 << (t+i) for i in range(t)]
        v = [1 << (2*t+i) for i in range(t)]
        y, z = 1 << (3*t), 2 << (3*t)
        edges = [a[i] | v[i] for i in range(t)] + [x[1] | a[0], y | v[0], y | v[1], y | z]
        edges.extend(x[i] | v[i] for i in range(1, t))
        edges.extend(a[i] | x[j] for i in range(1, t) for j in range(i+1, t+1))
        rank = rank_function(edges)
        all_v = sum(x)+sum(a)+sum(v)+y+z
        assert rank(all_v) == t+2
        for cut in [z, a[0] | v[0], sum(x)]:
            assert rank(all_v ^ cut) == t+1
        for cut in [a[0], v[0]]:
            assert rank(all_v ^ cut ^ y) == t+2
    print("Five block widths checked")


if __name__ == "__main__":
    check()
    check_compression()
    check_blocks()
