"""Frozen-witness regressions for UnrestrictedLoads, standard library only."""
from collections import Counter
from itertools import combinations
from random import Random
from record_splits import conflicts, e, pairs, rank, safe, subsets
from shared_tips import union
from recipient_swaps import blockers

stats = Counter()
rng = Random(151)


def omit(r, y, bad):
    # Only branch on recipient vertices of actual conflicts.
    def rec(kept):
        w = next((a for a in bad if a <= kept | y), None)
        if w is None:
            return r-kept
        return min((rec(kept-{x}) for x in sorted(w & kept, reverse=True)), key=len)
    return rec(r)


def replace(r, t, z, assignment, bad):
    # assignment[name] = (leaf, source tip), assigned edges disjoint
    y = {p for _, p in assignment.values()}
    leaves = {v for v, _ in assignment.values()}
    assert len(leaves) == len(assignment) == len(y)
    assert not leaves & assignment.keys()
    assert not (leaves | assignment.keys()) & z
    for x, (leaf, tip) in assignment.items():
        assert frozenset((x, leaf, tip)) in bad
        assert all(x in a for a in blockers(tip, r-z, bad))
        assert not blockers(x, t, bad) and not blockers(leaf, t, bad)
    old = omit(r, y, bad)
    new = ((old | z)-leaves) | assignment.keys()
    assert len(new) <= len(old)+len(z)
    assert safe((r-new) | y, bad)
    stats['restored leaves'] += len(old & leaves)
    stats['replacements'] += 1
    return new, y


def virtual_control():
    # Two repeated names, three distinct sources. Each pair of source
    # points has a further tip outside the assigned recipient edges.
    r = frozenset({0, 1} | set(range(10, 31)))
    ts = [{2+2*i, 3+2*i} for i in range(3)]
    edges, removals, assignments = set(), [], []
    for i, t in enumerate(ts):
        z = set()
        assigned = {}
        for j, p in enumerate(sorted(t)):
            leaf = 10+2*i+j
            assigned[j] = (leaf, p)
            edges.update(pairs((j, leaf, p)))
            for q in (19+4*i+2*j, 20+4*i+2*j):
                edges.add(e(p, q))
                z.add(q)
        edges.update(pairs(t | {16+i}))
        removals.append(z)
        assignments.append(assigned)
    bad = conflicts(r | union(ts), edges)
    assert safe(r, bad)
    # A matching of private bare edges covers all source points.
    assert all(e(p, 19+2*(p-2)) in bad for p in union(ts))
    for i, j in combinations(range(3), 2):
        for names in subsets({0, 1}):
            rr, requests, budget = set(r), set(), 0
            for b in (i, j):
                a = {x: assignments[b][x] for x in names}
                new, y = replace(r, ts[b], removals[b], a, bad)
                rr -= new
                requests.update(y)
                budget += len(new)
                if len(names) == 2:
                    assert not safe((r-removals[b]-names) | y, bad)
            assert safe(rr | requests, bad)
            assert len(r-rr) <= budget-len(names)
            stats['shared insertions'] += 1


def flags(both_heavy):
    # In each source a common first point has high load. The other
    # endpoint is either also common or private to a principal label.
    a, b, m = 1, 3, 5
    edges, requests, banks = set(), [], []
    r = set(range(m))
    n = m
    for _ in range(5):
        x = n
        n += 1
        ys = [n] * m if both_heavy else list(range(n, n+m))
        n += len(set(ys))
        ts = {x} | set(ys)
        banks.append(ts)
        requests.append({j:e(x, ys[j]) for j in range(m)})
        for j in range(m):
            edges.update(pairs({x, ys[j], j}))
        for t in ts:
            edges.add(e(t, n))
            r.add(n)
            n += 1
    bad = conflicts(r | union(banks), edges)
    assert safe(r, bad)
    marked = {j:[] for j in range(m)}
    sa, sb = set(), set()
    for step in range(4):
        tests = [(step, 4) for _ in range(m)]
        counts = Counter(x for j, indices in enumerate(tests) for i in indices
                         for x in requests[i][j])
        sa.update(x for x in counts if counts[x] > a)
        sb.update(x for x in counts if counts[x] > b)
        for j, indices in enumerate(tests):
            i, k = indices
            assert any(counts[x] > b for x in requests[i][j])
            assert not any(e(x, y) in edges for x in requests[i][j] for y in requests[k][j])
            marked[j].append(i)
    assert len(sa) <= 8*len(banks)*len(r)/a and len(sb) <= 8*len(banks)*len(r)/b
    p = sa if both_heavy else sb
    by_source = [set() for _ in banks]
    for j, indices in marked.items():
        double = [i for i in indices if requests[i][j] <= sa]
        assert (len(double) >= 2) == both_heavy
        for i in indices[:2]:
            block = requests[i][j]
            assert len(block-p) == (0 if both_heavy else 1)
            by_source[i].update(block)
    paid = [omit(r, y, bad) for y in by_source]
    assert sum(map(len, paid))-len(union(paid)) >= m
    assert safe((r-union(paid)) | (union(by_source)-p), bad)
    stats['flags'] += 4*m


def random_checks():
    v = frozenset(range(10))
    for _ in range(180):
        edges = set()
        for a in pairs(v):
            if rng.random() < .44 and not any(all(b in edges | {a} for b in pairs(a | z))
                                               for z in pairs(v-a)):
                edges.add(a)
        bad = conflicts(v, edges)
        c = rank(v, bad)
        r = rng.choice([s for s in subsets(v) if len(s) == c and safe(s, bad)])
        t = v-r
        t = rng.choice([s for s in subsets(t) if safe(s, bad)])
        u = r
        while True:
            options = [(a, b) for x in t for a in blockers(x, u, bad)
                       for b in blockers(x, u, bad) if not a & b]
            if not options:
                break
            i, j = rng.choice(options)
            u = u-i-j
        free = {x for x in u if not blockers(x, t, bad)}
        arcs = {x:[] for x in free}
        for x in t:
            w = blockers(x, u, bad)
            if not w:
                continue
            name = min(frozenset.intersection(*w))
            for pair in w:
                if pair <= free:
                    arcs[name].append((next(iter(pair-{name})), x))
        load, assigns = Counter(), {}
        for name in arcs:
            options = [item for item in arcs[name] if load[item[0]] < 2]
            if options:
                assigns[name] = rng.choice(options)
                load[assigns[name][0]] += 1
        assert len(free)-len(assigns) <= c/2+c-len(t)
        for subset in subsets(assigns):
            if subset and len(subset | {assigns[x][0] for x in subset}) == 2*len(subset):
                replace(r, t, r-u, {x:assigns[x] for x in subset}, bad)


if __name__ == '__main__':
    virtual_control()
    flags(False)
    flags(True)
    random_checks()
    assert stats['restored leaves']
    print(dict(stats))
