"""PinnedTriangles local checks. No extremality assumed."""
from fractions import Fraction
from itertools import combinations, product
from shared_diamond_payments import forbidden, sets, safe


def strip(j):
    v = set(range(2*(3*j+3)))
    edges = {frozenset((x, y)) for x, y in combinations(v, 2)
             if 1 <= abs(x//2-y//2) <= 2}
    return v, edges


def extraction():
    # Two tips sharing an edge and a bare pendant edge.
    v = set(range(5))
    edges = {frozenset(e) for e in [(0, 1), (1, 2), (0, 2),
                                    (0, 3), (1, 3), (2, 4)]}
    fs = forbidden(v, edges)
    weight = [2, 1, 4, 3, 5]
    families = [a for a in sets(v) if safe(a, fs)]
    count = 0
    for q, f, s in product(families, repeat=3):
        if q & f & s or any(e <= q & f for e in edges):
            continue
        mult = [sum(x in a for a in (q, f, s)) for x in v]
        bad = {x for x in v if mult[x] < 2}
        assert sum(weight[x] for x in bad) <= sum(
            weight[x]*(2-mult[x]) for x in v)
        col = {x: next(i for i, a in enumerate((q, f, s)) if x not in a)
               for x in v-bad}
        for t in fs:
            if not t & bad:
                assert {col[x] for x in t} == {0, 1, 2}
        assert all(col[x] == 0 for x in v-bad-q)
        assert not any(e <= {x for x in col if col[x] == 2} for e in edges)
        for d in sets(v-q):
            residual = forbidden(v-d, edges)
            if not safe(q, residual):
                continue
            for e in residual:
                if len(e) == 2 and not e & bad:
                    assert any(col[x] == 0 for x in e)
            for e in edges:
                tips = {x for x in v-e if e | {x} in fs}
                if tips and tips <= d:
                    assert all((e | {x}) & bad for x in tips)
        count += 1
    return count


def rank(length, deleted):
    # The last two occupancy bits determine all further triangle tests.
    dp = {(0, 0): 0}
    for i in range(length):
        new = {}
        for (a, b), value in dp.items():
            for c in range(3-int(i in deleted)):
                if a and b and c:
                    continue
                key = b, int(c > 0)
                new[key] = max(new.get(key, 0), value+c)
        dp = new
    return max(dp.values())


def paths():
    for j in (1, 2, 4, 8, 23, 100):
        length = 3*j+3
        assert rank(length, set()) == 4*(j+1)
        assert rank(length, {0, length-1}) == 4*(j+1)-1
        if j > 4:
            continue
        v, edges = strip(j)
        d = {0, 2*(length-1)}
        fs = forbidden(v, edges)
        after = forbidden(v-d, edges)
        assert all(len(t) == 3 for t in fs | after)
        assert after == {t for t in fs if not t & d}
        strands = [{2*i+a for i in range(length)} for a in range(2)]
        pos = [frozenset(2*x for x in range(i, i+3))
               for i in range(0, length, 3)]
        neg = [frozenset(2*x for x in range(i, i+3))
               for i in range(1, length-2, 3)]
        assert set(pos+neg) <= fs and set.union(*map(set, pos)) == strands[0]
        # Coefficient check for every indicator vector simultaneously.
        for x in v:
            coeff = sum(x in t for t in pos)-sum(x in t for t in neg)
            assert coeff == int(x in d | {2*(length-2)})
        assert len(pos)-len(neg) == 1
        q = {x for x in v-d if (x//2) % 3}
        assert safe(q, after) and len(q) == 4*(j+1)-1
        assert sum(2-len(q & t) for t in pos) == 1


def shared():
    # Four alternative routes in the same two-twin strip. The interior
    # includes pool points. Conditioning only on both pins is essential.
    v, edges = strip(2)
    fs = forbidden(v, edges)
    pool = {0, 1, 2, 3, 16, 17}
    records = []
    for a, b in product(range(2), repeat=2):
        chain = [a, 6+a, 12+a]
        tips = {a, 16+b}
        physical = set(chain) | tips | {14+b}
        assert frozenset([12+a, 14+b, 16+b]) in fs
        for i, (x, y) in enumerate(zip(chain, chain[1:])):
            e = {6*i+2+b, 6*i+4+b}
            assert all(frozenset(e | {z}) in fs for z in (x, y))
            physical |= e
        records.append((tips, physical, Fraction(1, 2)))
    assert max(sum(w for _, r, w in records if x in r) for x in v) == 1
    for b in range(2, len(pool)+1):
        outcomes = [sum(w for p, _, w in records if p <= set(d))
                    for d in combinations(pool, b)]
        assert Fraction(sum(outcomes), len(outcomes)) == Fraction(
            2*b*(b-1), len(pool)*(len(pool)-1))


if __name__ == "__main__":
    n = extraction()
    paths()
    shared()
    print("PinnedTriangles passed:", n, "triples, strand ranks and shared loads")
