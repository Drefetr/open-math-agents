"""Finite checks of RestoredSwitches with frozen bare edges and triangles."""
from collections import Counter
from itertools import combinations
from random import Random
from record_splits import e, pairs, safe, conflicts, subsets
from recipient_swaps import extend

rng = Random(498)
stats = Counter()
empty = frozenset()


def union(items):
    return empty.union(*items)


def verify(w, h, j, ys, opts, f):
    assert safe(h, f) and safe(w | j, f)
    assert len(j) == len(extend(w, h-w, f))
    assert not union(ys) & (w | h) and len(union(ys)) == sum(map(len, ys))
    ls = [j-o for o in opts]
    ks = [o-j for o in opts]
    ids = frozenset(range(len(ys)))

    def collect(row, a):
        return union(row[i] for i in a)

    def direct(a):
        return w | (j-collect(ls, a)) | collect(ys, a) | collect(ks, a)

    failures = []
    for a in subsets(ids):
        y = collect(ys, a)
        if len(a) == 1:
            assert safe(direct(a), f)
            assert len(extend(w | y, h-w, f)) == len(j)-len(y)
            assert len(direct(a)) == len(w)+len(j)
        if len(a) == 2 and safe(w | y, f):
            assert len(extend(w | y, h-w, f)) <= len(j)-len(y)
        if not safe(direct(a), f) and not any(b <= a for b in failures):
            assert len(a) in (2, 3)
            failures.append(a)
            for edge in f:
                if edge <= direct(a):
                    for i in a:
                        assert edge & (direct(a)-direct(a-{i}))
            stats['failed pairs' if len(a) == 2 else 'failed triples'] += 1
    for a in subsets(ids):
        if any(b <= a for b in failures):
            continue
        assert safe(direct(a), f)
        k = collect(ks, a)
        nbr = {u: {v for v in j if any({u, v, t} in f for t in w)} for u in k}
        mate = {}

        def visit(u, seen):
            for v in nbr[u]-seen:
                seen.add(v)
                if v not in mate or visit(mate[v], seen):
                    mate[v] = u
                    return True
            return False

        for u in k:
            assert visit(u, set())
        mu = {u: v for v, u in mate.items()}
        for i, t in combinations(a, 2):
            assert ls[i] & ls[t] == {mu[u] for u in ks[i] & ks[t]}
        core = {u for u in k if sum(u in ks[i] for i in a) >= 2}
        loss = {mu[u] for u in core}
        assert loss == union(nbr[u] for u in core)
        base = (j-loss) | core
        assert safe(w | base, f) and len(base) == len(j)
        stats['shared shifts'] += bool(core)
        for i in a:
            assert len(ls[i]-loss) == len(ys[i])+len(ks[i]-core)
        for i, t in combinations(a, 2):
            assert not (ls[i]-loss) & ls[t] and not (ks[i]-core) & ks[t]
        for b in subsets(a):
            row = w | (base-(collect(ls, b)-loss)) | collect(ys, b) | collect(ks, b)
            assert safe(row, f) and safe(direct(b), f)
            assert len(row) == len(direct(b)) == len(w)+len(j)
            stats['row comparisons'] += 1
    return failures


def planted(m):
    s, p, u = 0, 1, 2
    x = list(range(3, 3+m))
    h = frozenset({p, u} | set(range(3+m, 3+4*m)))
    j = frozenset({p} | {t for t in h if t > u and (t-3-m)%3 != 2})
    edges = set(pairs((s, p, u)))
    opts = []
    for i, y in enumerate(x):
        a = 3+m+3*i
        b, z = a+1, a+2
        edges |= set(pairs((s, a, z))) | set(pairs((s, b, z)))
        edges |= {e(y, t) for t in (p, a, b)}
        opts.append((j-{p, a, b}) | {u, z})
    n = 4+4*m
    r = frozenset(range(n, 2*n))
    edges |= {e(i, i+n) for i in range(n)}
    edges |= {e(s, y+n) for y in x+[n-1]}
    f = conflicts(frozenset(range(2*n)), edges)
    assert all(e(i, i+n) in f for i in range(n)) and safe(r, f)
    assert sum(e(s, t) in f for t in r) == m+2 and len(h)-len(j) == m+1
    for base in (j, (j-{p}) | {u}):
        for y in x:
            assert sum(e(y, t) in f for t in base) >= 2
    assert not verify(frozenset({s}), h, j, [frozenset({t}) for t in x], opts, f)


def run():
    for m in range(2, 5):
        planted(m)
    for count in (2, 3):
        h = frozenset(range(count))
        x = frozenset(range(count, 2*count))
        f = conflicts(h | x, set(pairs(x)) | {e(i, i+count) for i in h})
        assert verify(empty, h, h, [frozenset({i+count}) for i in h],
                      [h-{i} for i in h], f) == [h]
    for _ in range(450):
        v = frozenset(range(10))
        edges = set()
        for ij in pairs(v):
            if rng.random() < .42 and not any(set(pairs(ij | kl)) <= edges | {ij}
                    for kl in edges if not ij & kl):
                edges.add(ij)
        f = conflicts(v, edges)
        w = frozenset({rng.randrange(10)})
        h = extend(empty, frozenset(rng.sample(sorted(v-w), 6)), f)
        j = extend(w, h, f)
        ys, opts = [], []
        for i in v-h-w:
            y = frozenset({i})
            if not safe(w | y, f):
                continue
            o = extend(w | y, h, f)
            if len(o) != len(j)-1:
                continue
            if any(safe(w | y | z, f) and len(extend(w | y | z, h, f)) > len(j)-2
                   for z in ys):
                continue
            ys.append(y)
            opts.append(o)
        verify(w, h, j, ys, opts, f)
        stats['random nontrivial lists'] += int(len(ys) >= 2)
    print(dict(stats))
    assert all(stats.values())


if __name__ == '__main__':
    run()
