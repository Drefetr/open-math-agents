"""Small direct checks of RowRank.md, standard library only."""
from itertools import product, combinations
from random import Random
from math import comb
from collections import Counter
from record_splits import e, pairs, safe, subsets, conflicts, rank


def binary(rows):
    base = {}
    for row in rows:
        x = sum(1 << i for i in row)
        while x:
            k = x.bit_length()
            if k not in base:
                base[k] = x
                break
            x ^= base[k]
    return len(base)


def matching(rows):
    owner = {}

    def visit(i, seen):
        for x in rows[i] - seen:
            seen.add(x)
            if x not in owner or visit(owner[x], seen):
                owner[x] = i
                return True
        return False
    return sum(visit(i, set()) for i in range(len(rows)))


def maximal(v, bad):
    return [s for s in subsets(v) if safe(s, bad) and
            not any(safe(s | {i}, bad) for i in v-s)]


def direct(v, ext, rows, q):
    sites = set(rows)
    edges = ext | q | {e(i, x) for i in sites for x in rows[i]}
    bad = conflicts(v | sites, edges)
    assert edges-ext <= bad
    return rank(v | sites, bad)


def arbitrary(v, ext, ulist, rng):
    sites = set(range(6, 11))
    q = {e(i, j) for i, j in pairs(sites) if (i-j) % 5 in (1, 4)}
    rows = {i: set() for i in sites}
    for i in sites:
        for x in v:
            if (rng.randrange(2) and not any(e(x, y) in ext for y in rows[i])
                    and not any(e(i, j) in q and x in rows[j] for j in sites-{i})):
                rows[i].add(x)
    exact = max(len(u)+len(t)-matching([rows[i] & u for i in t])
                for u in ulist for t in maximal(sites, q))
    assert exact == direct(v, ext, rows, q)


def check(v, ext, ulist, a, b):
    p = len(a)
    rows = {6+2*i+k: (a[i] if k == 0 else b[i]-a[i]) for i in range(p) for k in (0, 1)}
    q = {e(6+2*i, 7+2*i) for i in range(p)}
    answer = direct(v, ext, rows, q)
    exact = 0
    for u in ulist:
        base = binary([r & u for r in a])-binary([r & u for r in b])
        for sig in product((0, 1), repeat=p):
            matrix = [rows[6+2*i+k] & u for i, k in enumerate(sig)]
            value = matching(matrix)
            assert value >= binary(matrix) >= base
            exact = max(exact, len(u)+p-value)
    assert exact == answer
    return exact


def group_test(v, ext, ulist, rng):
    groups = [set() for _ in range(3)]
    for x in v:
        g = rng.choice(groups)
        if not any(e(x, y) in ext for y in g):
            g.add(x)
    out = [set() for _ in groups]
    b = []
    for i, g in enumerate(groups):
        used = set()
        for j, other in enumerate(groups):
            if i != j and rng.randrange(2) and safe(used | other, ext):
                out[i].add(j)
                used |= other
        b.append(used | g)
    value = check(v, ext, ulist, groups, b)
    exact = bound = 0
    for u in ulist:
        j = {i for i, g in enumerate(groups) if u & g}
        best = width = 0
        for w in subsets(j):
            nbr = j & set().union(*(out[i] for i in w))
            if not nbr & w:
                width = max(width, len(w))
                best = max(best, len(w)-sum(len(u & groups[i])-1 for i in nbr))
        assert width <= binary([(out[i] | {i}) & j for i in j])
        exact = max(exact, 3+len(u)-len(j)+best)
        bound = max(bound, 3+len(u)-len(j)+width)
    assert exact == value <= bound


def family(s):
    p = 2**s - 1
    mask = [{j for j in range(1, p+1) if (i & j).bit_count() % 2}
            for i in range(1, p+1)]
    assert matching(mask) == p and binary(mask) == s
    assert all(len(a & b) == 2**(s-2) for a, b in combinations(mask, 2))


def runs(p):
    for k in range(1, p):
        counts = Counter(sum((x+1) % p not in u for x in u)
                         for u in combinations(range(p), k))
        for j in range(1, min(k, p-k)+1):
            assert counts[j]*j == p*comb(k-1, j-1)*comb(p-k-1, j-1)
            assert counts[j] <= 2*comb(k, j)*comb(p-k, j)


if __name__ == "__main__":
    rng = Random(151)
    v = set(range(6))
    count = 0
    for _ in range(140):
        ext = {a for a in pairs(v) if rng.random() < .32}
        if any(all(a in ext for a in pairs(z)) for z in combinations(v, 4)):
            continue
        ulist = maximal(v, conflicts(v, ext))
        arbitrary(v, ext, ulist, rng)
        a, b = [], []
        for i in range(3):
            left, right = set(), set()
            for x in v:
                row = rng.choice([left, right])
                if rng.randrange(2) and safe(row | {x}, ext):
                    row.add(x)
            a.append(left)
            b.append(left | right)
        check(v, ext, ulist, a, b)
        group_test(v, ext, ulist, rng)
        count += 1
    print(count, "exteriors passed general, paired and grouped checks")
    for s in range(3, 8):
        family(s)
    print("Incidence masks, dimensions 3 through 7 passed")
    for p in range(2, 13):
        runs(p)
    print("Cyclic trace counts through 12 groups passed")
