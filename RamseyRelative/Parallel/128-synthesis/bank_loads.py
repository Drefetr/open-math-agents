"""Local tests for BankLoads. Exact rational incidence rounding."""
from collections import Counter
from itertools import combinations

from sympy import Matrix, Rational
from support_price import book, supports
from shared_diamond_payments import forbidden, safe, sets


def two_charges():
    # First spine appears against three partners. Two spines share a tip.
    # Final spine loses its sole tip and must never be assigned.
    rows = [{6, 7, 8}, {6, 9}, {10}]
    v, edges, _ = book(rows)
    bank = [{0, 1, 4, 5}, {2, 3}, {6}, {7}, {8}, {9}, {10}]
    fs = forbidden(v, edges)
    assert all(safe(t, fs) for t in bank)
    side = {x: i for i, t in enumerate(bank) for x in t}
    tips = supports(v, edges)
    requests, sole = [], set()
    for pair, options in tips.items():
        if len({side[x] for x in pair}) > 1:
            continue
        for z in options:
            if options == {z}:
                sole.add(z)
            else:
                requests.append((pair, z, options-{z}))
    assert sole == {10} and len(requests) == 5
    both = checks = 0
    for u in sets(v):
        lost = {e for e, s in tips.items() if len(s) >= 2 and
                (e & u or len(s-u) < 2)}
        inside, outside = [], []
        for e, z, options in requests:
            if options <= u:
                (inside if z in u else outside).append((e, z))
        assert len(inside) <= (len(bank)-1)*len(u)
        assert len(outside) == len({e for e, z in outside})
        assert {e for e, z in outside} <= lost
        both += bool(inside and outside)
        checks += 1
    assert both
    return checks


def separate():
    # Six disjoint triangle cores. One spare reused four times, another
    # is the opposite vertex of the last triangle in the same list.
    rows = [{12+i, 18} for i in range(4)]+[{16, 17}, {17, 19}]
    v, edges, _ = book(rows)
    tips = supports(v, edges)
    bank = [set(range(12)), set(range(12, 19))]
    assert all(safe(t, forbidden(v, edges)) for t in bank)
    entries = []
    for i, row in enumerate(rows):
        spine = frozenset((2*i, 2*i+1))
        assert tips[spine] == row
        entries.append((spine | {12+i}, next(iter(row-{12+i}))))
    freq = Counter(w for core, w in entries)
    fixed = {w for w in freq if freq[w] > 2}
    assert fixed == {18}
    candidates = [(core, w) for core, w in entries if not core & fixed]
    bits = set.union(*bank)-fixed
    # Check exact retention for each entry on its own bits.
    for core, w in candidates:
        local = (core | {w}) & bits
        successes = [y for y in sets(local) if not core & y and
                     (w in y or w not in bits)]
        assert len(successes)*16 >= 2**len(local)
    moved = fixed | {17}
    keep = [(core, w) for core, w in candidates if not core & moved and
            w not in bits-moved]
    assert len(keep) == 5
    assert all(w not in set.union(*bank)-moved for _, w in keep)


def rounding():
    # Distinct pairs of members, with repeated external tips.
    m = 6
    pairs = list(combinations(range(m), 2))
    entries = []
    for i, j in pairs:
        for k in range(2):
            entries.append(((i, j), {(i, 2*k), (i, 2*k+1), (j, 2*k), ('tip', k)}))
    v = sorted(set.union(*(s for _, s in entries)), key=str)
    a = Matrix([[int(x in s) for _, s in entries] for x in v])
    b = Matrix([[int(p == q) for q, _ in entries] for p in pairs])
    x = Matrix([Rational(1, 2)]*len(entries))
    old = a*x
    moves = 0
    while True:
        ix = [i for i, z in enumerate(x) if 0 < z < 1]
        if not ix:
            break
        rows = [list(row) for row in b[:, ix].tolist() if sum(row)]
        rows += [list(row) for row in a[:, ix].tolist() if sum(row) > 8]
        assert len(rows) < len(ix)
        direction = Matrix(rows).nullspace()[0]
        step = min((1-x[i])/z if z > 0 else -x[i]/z
                   for i, z in zip(ix, direction) if z)
        for i, z in zip(ix, direction):
            x[i] += step*z
        moves += 1
    assert all(z in (0, 1) for z in x)
    assert all(z == 1 for z in b*x)
    assert max(a*x-old) <= 8
    return moves


def subfamily():
    # Pair 01 shares a point with 12 (three indices) and 45 (four indices).
    ids = set(range(12))
    records = {ij: {ij} for ij in combinations(sorted(ids), 2)}
    for ij in [(0, 1), (1, 2), (4, 5)]:
        records[ij].add("shared")
    missing = [(0, 2), (3, 5)]
    for ij in missing:
        del records[ij]
    bad = list(map(frozenset, missing))
    clashes = [frozenset(i+j) for i, j in combinations(records, 2)
               if records[i] & records[j]]
    assert {len(s) for s in clashes} == {3, 4}
    z = Rational(1, 2)
    # Here the sharper list counts allow rate 1/2.
    def score(chosen, remaining):
        return len(chosen)+z*len(remaining)-sum(
            z**len(x-chosen) for x in bad+clashes if x <= chosen | remaining)
    start = score(set(), ids)
    assert start >= len(ids)*z/2
    keep, left = set(), ids.copy()
    while left:
        v = min(left)
        left.remove(v)
        if score(keep | {v}, left) > score(keep, left):
            keep.add(v)
    for x in bad+clashes:
        if x <= keep:
            keep.remove(min(x))
    assert len(keep) >= start
    chosen = [records[p] for p in combinations(sorted(keep), 2)]
    assert len(set.union(*chosen)) == sum(map(len, chosen))
    return len(keep)


if __name__ == "__main__":
    separate()
    print("BankLoads passed. Server subsets exact rounding moves and extracted members:",
          two_charges(), rounding(), subfamily())
