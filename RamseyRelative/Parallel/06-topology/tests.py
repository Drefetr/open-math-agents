"""Direct checks of the constructions and of the two-list reduction."""
from itertools import combinations, permutations

from topology import V, catalogue, frames, free, image, independent, subsets


def meets(row, traces):
    return all(not set(row).isdisjoint(t) for t in traces)


def triangle_free(edges, vertices):
    return all(any(a not in edges for a in subsets(t, 2)) for t in subsets(vertices, 3))


def identify(reps, e):
    canon = min(image(e, p) for p in permutations(V))
    return [r for r, _ in reps].index(canon) + 1


def full_check(p, je, b, edges, rows):
    # Distinct names for the two blocks. Check the completed graph from scratch.
    sites = 'abcdefg'
    h = set(je)
    h.update(sites[int(i)] + sites[int(j)] for i, j in edges)
    h.update(q + t for row, t in zip(rows, sites) for q in row)
    assert set(je) == {e for e in h if set(e) <= set(p)}
    assert triangle_free(h, p + sites)
    assert not independent(h, p + sites, b + 2)
    assert independent(edges, V, 3) and not independent(edges, V, 4)


def fixed_graph(p, je, b, e):
    """All independent rows allowed. Check nonedges and independent triples."""
    tops, nears = [independent(je, p, k) for k in (b, b-1)]
    pool = [z for k in range(b + 1) for z in independent(je, p, k)]
    # One bit per possible row. A pair or triple is legal if the rows
    # have no common missed trace at the corresponding rank.
    def mask(test):
        return sum(1 << i for i, z in enumerate(pool) if test(z))

    def misses(z, fam):
        return sum(1 << i for i, t in enumerate(fam) if set(z).isdisjoint(t))

    mt = [misses(z, tops) for z in pool]
    mn = [misses(z, nears) for z in pool]
    disjoint = [mask(set(z).isdisjoint) for z in pool]
    pair = [sum(1 << i for i, y in enumerate(mt) if not x & y) for x in mt]
    triple = {x & y: 0 for x in mn for y in mn}
    for xy in triple:
        triple[xy] = sum(1 << i for i, z in enumerate(mn) if not xy & z)
    degree = [sum(i in a for a in e) for i in V]
    allowed = [mask(lambda z: len(z) + d <= b + 1) for d in degree]
    nonadj = [[free(e, V[i] + V[j]) for j in range(7)] for i in range(7)]
    rows = []
    answer = []

    def visit(h, domains):
        if h == 7:
            answer.append(tuple(pool[i] for i in rows))
            return
        choices = domains[h]
        while choices:
            bit = choices & -choices
            choices ^= bit
            i = bit.bit_length() - 1
            pending = domains.copy()
            for j in range(h + 1, 7):
                if nonadj[h][j]:
                    pending[j] &= pair[i]
                    for k, r in enumerate(rows):
                        if nonadj[k][h] and nonadj[k][j]:
                            pending[j] &= triple[mn[r] & mn[i]]
                else:
                    pending[j] &= disjoint[i]
                if not pending[j]:
                    break
            else:
                rows.append(i)
                visit(h + 1, pending)
                rows.pop()
    visit(0, allowed)
    return answer


def menus(p, je, b, base, flag):
    """Normal form with first five rows in order 1,2,3,u,v.
    Use integer indices 0..4 for those sites. Return all disjoint completions.
    """
    top, near = [independent(je, p, n) for n in (b, b-1)]
    assert len(base) == 5 and all(free(je, r) for r in base)
    cross = {str(i)+str(j) for i in range(3) for j in (3, 4)
             if set(base[i]).isdisjoint(base[j])}
    if not ({'03', '24'} <= cross and ('13' in cross or {'23', '14'} <= cross)):
        return []
    for rank, fam in ((2, top), (3, near)):
        for t in independent(cross, '01234', rank):
            if not meets(''.join(base[int(i)] for i in t), fam):
                return []

    def choices(nbr):
        allowed = sorted(set(p) - set(''.join(base[int(i)] for i in nbr)))
        others = sorted(set('01234') - set(nbr))
        demands = set()
        for rank, fam in ((1, top), (2, near)):
            for t in independent(cross, others, rank):
                block = set(''.join(base[int(i)] for i in t))
                demands.update(q for q in fam if block.isdisjoint(q))
        return [z for k in range(b + 1) for z in independent(je, allowed, k)
                if meets(z, demands)]

    nr, ns = '0', '12' if flag else '1'
    e = sorted(cross | {'05', '16', '56'} | ({'26'} if flag else set()))
    left, right = choices(nr), choices(ns)
    return [(e, (*base, x, y)) for x in left for y in right if set(x).isdisjoint(y)]


def separation(reps):
    p, je, b = '012345', '01 02 03 14 15 24 35'.split(), 3
    assert triangle_free(je, p) and not independent(je, p, b + 1)
    top, near = [independent(je, p, k) for k in (b, b-1)]
    pool = [x for k in range(b + 1) for x in independent(je, p, k)]
    assert [a for a in pool if meets(a, top)] == ['25', '34']
    assert meets('2534', near) and meets('01', top)
    assert not any(meets(y, [i for i in near if set(i).isdisjoint('25')
                             or set(i).isdisjoint('34')]) for y in pool)
    print("six-label tops", *top, "nears", *near)
    counts, replayed = [], 0
    for e, _ in reps:
        solutions = fixed_graph(p, je, b, e)
        counts.append(len(solutions))
        for z in solutions:
            full_check(p, je, b, e, z)
            order = next(frames(e))
            rr = tuple(z[int(i)] for i in order)
            flag = ''.join(sorted((order[2], order[6]))) in e
            completions = menus(p, je, b, rr[:5], flag)
            assert rr in [t for _, t in completions]
            for d, t in completions:
                full_check(p, je, b, d, t)
                replayed += 1
    print("fixed labelled representatives, unrestricted row counts", *counts)
    print("menu completions checked (with multiplicity)", replayed)
    assert [i + 1 for i, count in enumerate(counts) if count] == [8]
    e = '05 06 14 16 23 25 34 36 45'.split()
    z = '25 34 34 2 5 0 1'.split()
    full_check(p, je, b, e, z)
    spare = [a for a in subsets(V, 2) if a not in e and triangle_free(e+[a], V)]
    assert spare == ['12'] and z[1] == z[2] == '34'
    print("explicit class", identify(reps, e), "rows", *z, "blocked edge", *spare)


def nine_labels(reps):
    # Private/Seven.md, section 3. Enumerate arbitrary rows, then try two
    # restricted constructions. The four orientations here are four row
    # orders on ONE abstract graph, not the four signed orientations.
    p, b = '012345678', 4
    je = '03 04 05 08 13 17 23 24 28 36 56 57 68 78'.split()
    assert triangle_free(je, p) and not independent(je, p, b+1)
    top, near = [independent(je, p, k) for k in (b, b-1)]
    counts = []
    for e, _ in reps:
        solutions = fixed_graph(p, je, b, e)
        counts.append(len(solutions))
        z = solutions[0]
        full_check(p, je, b, e, z)
        order = next(frames(e))
        rr = tuple(z[int(i)] for i in order)
        flag = ''.join(sorted((order[2], order[6]))) in e
        opts = menus(p, je, b, rr[:5], flag)
        assert rr in [t for _, t in opts]
    print("nine-label unrestricted counts", *counts)
    print("A A' D D' | outside pairs | repeat completions | witness-template completions")
    a, ap, d, dp = '25', '46', '125', '146'
    for x, y, h, j in [(a, ap, d, dp), (ap, a, dp, d), (d, dp, a, ap), (dp, d, ap, a)]:
        assert set(x).isdisjoint(j) and all(meets(w, top) for w in (x,y,h,j))
        assert meets(x+y, near) and meets('37', [t for t in near if set(t).isdisjoint(x+h)])
        outer = sorted(set(p) - set(x+y))
        pool = [z for k in range(b+1) for z in independent(je, outer, k)]
        assert not any(meets(z, top) for z in pool)
        pairs = [(u, v) for u in pool for v in pool if meets(u+v, top)]
        repeated = [sol for u, v in pairs for sol in menus(p, je, b, (x,x,y,u,v), False)]
        witness = []
        for z, r in pairs:
            if not set(r).isdisjoint(h) or not meets(j+z+r, near):
                continue
            room = sorted(set(p) - set(h+j+z))
            witness.extend((w,z,r) for k in range(b+1) for w in independent(je,room,k)
                           if meets(w+r,top))
        print(x, y, h, j, '|', len(pairs), '|', len(repeated), '|', len(witness))
        if x == a:
            edge = sorted('03 04 13 14 23 24 05 16 56'.split())
            rows = (a,a,ap,'01','37','18',ap)
            assert (edge, rows) in repeated
            full_check(p, je, b, edge, rows)


def copy_test():
    # Trace-level iff for a fixed chosen partner 4, even with p nonempty.
    # Bits refer to p, 2, 3, 4, 5, T. Sites have independent rows and
    # disjoint rows on edges by hypothesis (hits may use different labels).
    old = '01 02 03 24 35'.split()
    new = old + ['16', '46']
    counts = []
    for k in (2, 3):
        old_sets = independent(old, '012345', k)
        new_sets = independent(new, V, k)
        old_valid = new_valid = copy_valid = 0
        for h in range(7):
            for mask in subsets('123456', h):
                if k == 2 and not set('2345') <= set(mask):
                    continue  # individual top property
                if k == 3 and not (set('23') & set(mask) and set('45') & set(mask)):
                    continue  # shore near properties
                if not meets(mask, old_sets):
                    continue
                old_valid += 1
                ok = meets(mask, new_sets)
                assert ok == ('6' in mask or (k == 3 and '5' in mask))
                new_valid += ok
                if '1' not in mask and (('6' in mask) == ('2' in mask)):
                    assert ok
                    copy_valid += 1
        counts.append((old_valid, new_valid, copy_valid))
    print('trace masks (old, extended, empty p with copy), top and near', counts)


def patterns(reps):
    for name, code in [
        ('outside', '03 04 13 14 23 24 05 16 56'),
        ('witness', '03 04 05 14 15 16 25 26 36'),
        ('cover', '02 15 16 24 25 34 35 46'),
        ('trim', '01 02 13 16 24 25 34 35 46'),
        ('induced', '01 02 03 24 35 16 46')]:
        e = code.split()
        assert triangle_free(e, V) and not independent(e, V, 4)
        print(name, "class", identify(reps, e), "independent triples", *independent(e, V, 3))
    # Original six sites 0=root, 1=p, 2,3=A,A', 4,5=D,D'.
    old = '01 02 03 24 35'.split()
    triples = independent(old, '012345', 3)
    eligible = [s for k in range(7) for s in independent(old, '012345', k)
                if meets(s, triples)]
    assert all('1' in s and ('4' in s or '5' in s) for s in eligible)
    print("old independent triple transversals", *eligible)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("enable assertions")
    r = catalogue()
    patterns(r)
    copy_test()
    separation(r)
    nine_labels(r)
