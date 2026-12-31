"""Finite checks for MixedConflicts.md. Run with assertions enabled."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import ceil, log
from cut_rewiring import powers, edge, conflicts


def mass(w, x):
    return sum(w[i] for i in x)


def entropy(w):
    return sum(x*log(x) for x in w.values())


def cost(w, bad, d):
    result = Q()
    for z in bad:
        p = Q(1)
        for i in z:
            p *= w[i]
        result += p/d**(len(z)-1)
    return result


def convert(w, bad, d):
    before = cost(w, bad, d)
    pairs = {z for z in bad if len(z) == 2}
    tri = {z for z in bad if len(z) == 3}
    for x, y in combinations(w, 2):
        xy = edge(x, y)
        tips = {i for i in w if xy | {i} in tri and i not in xy}
        if xy in pairs or mass(w, tips) > d:
            pairs.add(xy)
            tri = {z for z in tri if not xy <= z}
    assert cost(w, pairs | tri, d) <= before
    return pairs | tri


def check(w, host, initial, v, d):
    bad = convert(w, initial, d)
    a_set = {x for x in w if edge(x, v) in bad}
    a = mass(w, a_set)
    b = cost(w, {z-{v} for z in bad if v in z and len(z) == 3}, d)/d
    k = max(1, ceil(Q(a, d)+b))
    assert all(len(a_set & z) <= 2 for z in bad)
    classes, left = [], set(a_set)
    while left:
        nb = {x: {y for y in left if edge(x, y) in host} for x in left}
        y = max(left, key=lambda i: mass(w, nb[i]))
        if mass(w, nb[y]) <= d:
            break
        part = nb[y]
        assert not any(e <= part for e in host)
        classes.append(part)
        left -= part
    m = len(classes)
    assert m <= k
    outcomes = [(True, set(), Q(1, 2)), (False, left, Q(1, 4))]
    outcomes += [(False, part, Q(1, 4*max(m, 1))) for part in classes or [set()]]
    assert sum(q for _, _, q in outcomes) == 1
    means = dict.fromkeys(w, Q())
    cp = Q()
    ent = 0
    for take, part, q in outcomes:
        nw = {i: (wt/q if i in part else wt) for i, wt in w.items()
              if i != v and (i not in a_set or i in part)}
        nb = {z for z in bad if z <= nw.keys()}
        if take:
            nb |= {z-{v} for z in bad if v in z and (z-{v}) <= nw.keys()}
        assert all(len(z) in (2, 3) for z in nb)
        for s in powers(nw.keys()):
            if not any(z <= s for z in nb):
                extended = s | ({v} if take else set())
                assert not any(z <= extended for z in initial)
        for i in nw:
            means[i] += q*nw[i]
        cp += q*cost(nw, nb, d)
        ent += float(q)*entropy(nw)
    assert means == {i: (0 if i == v else wt) for i, wt in w.items()}
    assert cp-cost(w, bad, d) <= 3*a+b*d
    assert ent-entropy(w) <= a*log(4*k)+1e-9
    return m, bad != initial, any(v in z and len(z) == 3 for z in bad)


def replay(v, host, d):
    bad = conflicts(v, host)
    bare = {z for z in bad if len(z) == 2}
    tri = bad-bare

    def run(selected):
        region, code = set(v), set()
        rounds = 0
        while len(region) > 2:
            start = len(region)
            rounds += 1
            aux = set()
            while len(region)*2 > start:
                live = [z for z in tri if z <= region and not any(f <= z for f in aux)]
                nb = lambda i, pairs: {j for j in region if edge(i, j) in pairs}
                for pairs in (aux, bare):
                    x = max(region, key=lambda i: (len(nb(i, pairs)), i))
                    if len(nb(x, pairs)) >= d:
                        if x in selected:
                            code.add(x)
                            region -= nb(x, pairs)
                        break
                else:
                    x = max(region, key=lambda i: (sum(i in t for t in live), i))
                    if x in selected:
                        code.add(x)
                        aux |= {z-{x} for z in live if x in z}
                region.remove(x)
                aux = {z for z in aux if z <= region}
                assert not any(f <= selected for f in aux)
        return code, rounds, region

    for s in powers(v):
        if not any(z <= s for z in bad):
            code, rounds, rest = run(s)
            assert s-code <= rest and rounds >= 1 and run(code) == (code, rounds, rest)


if __name__ == "__main__":
    v = set(range(8))
    host = {edge(x, y) for x, y in combinations(v, 2) if x % 3 != y % 3}
    tri = conflicts(v, host)
    seen = set()
    for d, pivot, count in product((1, 3, 6), v, (0, 2, 5, 8, len(host))):
        pairs = set(sorted(host, key=sorted)[:count])
        t = {z for z in tri if not any(p <= z for p in pairs)}
        w = {x: Q(1+x % 3) for x in v}
        seen.add(check(w, host, pairs | t, pivot, d))
    assert all(any(outcome[i] for outcome in seen) for i in range(3))
    replay(v, host, 2)
    print("Mixed costs, conversion, feasibility, entropy, phase replay passed.")
