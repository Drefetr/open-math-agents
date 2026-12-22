"""Independent certificate replay for the saturated 111-edge instance. Python 3.10+."""
import json
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import lcm
from pathlib import Path

if not __debug__:
    raise RuntimeError("This replay requires assertions")
SOURCE = Path(__file__).resolve().parents[2] / "hall/edge111"
PRICES = json.loads((SOURCE / "Prices.json").read_text())
# Use the cap table in integration/round3/Private.md. The empty positions
# at d = 12,13 need only the elementary group bound.
ZMAX = (17, 13, 8, 5, 2, 0)
CAPS = {(8, 17): 21, (9, 13): 18, (9, 12): 26, (9, 11): 30,
        (10, 8): 24, (10, 7): 30, (10, 6): 33, (10, 5): 35,
        (11, 5): 22, (11, 4): 26}
P60 = {8: 60, 9: 120, 10: 120, 11: 90, 12: -420}
TYPES = [(d, b) for b in range(4) for d in range(8 + b, 13)]


@cache
def scores(d, additions=0, private=0):
    # z counts the enlarged unhit set. singles counts old private positions.
    return [(3*q - singles, q, singles)
            for z in range(additions, ZMAX[d-8] + 1)
            for q in (42 - z + additions,)
            for singles in range(q + 1)
            if singles + private <= CAPS.get((d, z), d * min(14-d, 5))]


@cache
def lower(d, additions=0, private=0):
    return min(scores(d, additions, private))[0]


@cache
def gain(d, free, private):
    # Enumerate every subset for insertion. Non-inserted partners are
    # discarded in that option. Only the all-unhit test uses all of them.
    best = lower(d, len(free), private if d > 8 else 0)
    for size in range(1, min(13-d, len(free)) + 1):
        for chosen in combinations(free, size):
            raw = 2 * sum(chosen)
            delta = min(raw - size + 1, *(raw - t + 14 - d - size for t in chosen))
            best = max(best, lower(d+size, 0, private) - delta)
    if d == 8 and free == (5, 5):
        best = max(best, 57)
    return best - lower(d)


def elementary():
    assert [lower(d) for d in range(8, 14)] == [52, 63, 75, 84, 96, 113]
    assert min(w-q for w, q, s in scores(13)) > 13 * 5
    # Hit counts for the two degree-eight partners. New unhits that become
    # singles and doubles account for a,b positions, and c old singles
    # become doubles. At least one partner hit is shared, so a+b <= 9.
    low = [(w, q, s) for w, q, s in scores(8, 2) if w <= 56]
    assert low == [(56, 28, 28)]
    after = {(56 + 2*a + 3*b + c, 28 + a + b, 28 + a - c)
             for a, b, c in product(range(11), repeat=3)
             if a+b <= 9 and a+2*b+c <= 10 and 56+2*a+3*b+c >= lower(10)}
    assert after == {(75, 37, 36)} and after.isdisjoint(scores(10))
    for d in P60:
        t = 13 - d
        assert (2*d*60-P60[d])*t + 60*(22*(d-8)-lower(d)) == 60*23
        assert 60*d-P60[d] >= 7*60
        assert all(lower(d, i) <= lower(d, i+1) for i in range(t))
    assert 23*25 + 2*42 - 22*28 == 43
    assert 8*4*4 - 4*23 - 11 > 4*43 - 11*15 + 4*4
    assert 4*43 - 11*18 + 4*4 < 0


def bare_shapes():
    # All three-edge bare graphs have at most six nonisolated vertices.
    # For each degree histogram generate every possible set of simultaneous
    # double blocks, recording just the sum of endpoint bare degrees.
    weights = defaultdict(set)
    for edges in combinations(combinations(range(6), 2), 3):
        links = [{j for j in range(6) if tuple(sorted((i, j))) in edges}
                 for i in range(6)]
        if any(links[i] & links[j] for i, j in edges):
            continue
        deg = list(map(len, links))
        hist = (19+deg.count(0), *(deg.count(i) for i in (1, 2, 3)))
        pairs = [set((i, j)) for i, j in combinations(range(6), 2) if links[i] & links[j]]
        for n in range(3):  # the third double block in a star violates link union
            for subset in combinations(pairs, n):
                pts = set().union(*subset)
                if len(pts) <= 3:
                    weights[hist].add(sum(deg[i] for i in pts))
    shapes = sorted(weights, key=lambda h: (h[0], h[1]))
    assert shapes == [(19, 6, 0, 0), (20, 4, 1, 0), (21, 2, 2, 0), (21, 3, 0, 1)]
    assert [weights[h] for h in shapes] == [{0}, {0, 2}, {0, 3}, {0, 2, 3}]
    return shapes, weights


SHAPES, WEIGHTS = bare_shapes()


@cache
def cells(degrees):
    # Build columns of the k by (25-k) contact-link matrix. Only columns
    # of weight >=2 matter. Their loss is 2*weight-3, hence 1 or 3.
    k = len(degrees)
    pairs = list(combinations(range(k), 2))
    result = []
    for common in range(3 if k == 3 else 1):
        for counts in product(range(9-3*common), repeat=len(pairs)):
            loss = 3*common + sum(counts)
            if loss > 8:
                continue
            cols = [tuple(range(k))]*common + [p for p, n in zip(pairs, counts) for _ in range(n)]
            singles = [d-sum(i in col for col in cols) for i, d in enumerate(degrees)]
            if min(singles) < 0 or sum(singles)+len(cols) > 25-k:
                continue
            shared = [[tuple(n for n, col in enumerate(cols) if i in col and j in col)
                       for j in range(k)] for i in range(k)]
            result.append((loss, shared))
    return result


def spoke_options(i, b, shared):
    # A simultaneous block uses a single bare edge per distinct column
    # at this endpoint. Also allow the weaker, inconsistent labellings of
    # the same spoke so we can compare counts with the published replay.
    partners = [j for j, cols in enumerate(shared[i]) if j != i and len(cols) == 1]
    for n in range(len(partners) + 1):
        for chosen in combinations(partners, n):
            used = {shared[i][j][0] for j in chosen}
            if len(used) <= b:
                consistent = all(shared[i][j][0] not in used for j in partners if j not in chosen)
                yield chosen, consistent


def rows(row):
    k = len(row)
    ds, bs = zip(*row)
    cost = 120 - 165*(k == 3) - sum(map(P60.get, ds))
    endpoint = 2 * (k == 2 and any(bs))
    # A single key choice suffices at loss >= 9, with no exchanges.
    yield tuple(sorted((d, b, k, 0, endpoint) for d, b in row)), cost + 540*(k > 1), 0, 0, True
    if k == 1:
        return
    for loss, shared in cells(ds):
        choices = [spoke_options(i, b, shared) for i, b in enumerate(bs)]
        for labelling in product(*choices):
            blocks, consistent = zip(*labelling)
            keys = []
            total = cost + 60*loss
            weight = 0
            for i, (d, b) in enumerate(row):
                free, private = [], 0
                blocked = False
                for j, (p, h) in enumerate(row):
                    if j == i:
                        continue
                    count = len(shared[i][j])
                    if count == 0 or (count == 1 and i not in blocks[j]):
                        free.append(13-p)
                    elif count == 1 or (count == 2 and h < 2):
                        private += 1
                    if i in blocks[j] and j in blocks[i]:
                        blocked = True
                g = gain(d, tuple(free), private)
                assert g >= 0
                total += (60 // (13-d)) * g
                flag = 5 if blocked else endpoint + (k == 2 and loss == 0)
                weight += b * blocked
                keys.append((d, b, k, g, flag))
            # In P3 + K2 give 3/4 on pairs, 1 on triples covering all
            # noncontacts without a common cell, and otherwise 1/4.
            path_cost = 45 if k == 2 else 60 if sum(ds)-loss == 22 else 15
            yield tuple(sorted(keys)), total, weight, path_cost, all(consistent)


def regenerate():
    limits = [{} for _ in SHAPES]
    coherent = [set() for _ in SHAPES]
    for k in (1, 2, 3):
        for row in combinations_with_replacement(TYPES, k):
            bs = [b for d, b in row]
            if sum(bs) > 3:  # contacts are independent
                continue
            shapes = [s for s, h in enumerate(SHAPES) if all(bs.count(b) <= h[b] for b in bs)]
            for keys, base, w, path_cost, ok in rows(row):
                for s in shapes:
                    if w not in WEIGHTS[SHAPES[s]]:
                        continue
                    price = base + ((0, path_cost, 30, 60)[s] if w else 0)
                    assert price >= 0, (s, keys, price)
                    limits[s][keys] = min(limits[s].get(keys, price), price)
                    if ok:
                        coherent[s].add(keys)
    assert all(keys == set(costs) for keys, costs in zip(coherent, limits))
    return limits, coherent


def admissible(n, d, a, b, z, p):
    # a,b count ones and twos, z counts zero intersections among twos,
    # p counts twos using a bare endpoint (flag 5 also counts).
    if a >= 2 or (a and p) or (n == 15 and a+b >= 3 and (a or p)):
        return None
    mult = 1 if b == p or (n == 15 and b >= 3) else 2 if n < 17 else 5
    return lower(d, (z+mult-1)//mult) - lower(d)


def centres(n, d, h, values, coeff, unit):
    # DP state = ones, twos, zero flags, endpoint flags, maximum gain.
    # Value is the minimum sum of x-g/t, scaled by unit. Every sequence
    # of priced keys is allowed until we check the terminal counts.
    t = 13-d
    options = {}
    for (p, b, k, g, flag), v in values.items():
        if (p, b) == (d, h):
            state = (k == 1, k == 2, flag in (1, 3), k == 2 and flag >= 2, g)
            x = v - g*(unit//t)
            options[state] = min(options.get(state, x), x)
    dp = {(0, 0, 0, 0, 0): 0}
    for _ in range(t):
        nxt = {}
        for (a, b, z, c, g), v in dp.items():
            for (A, B, Z, C, G), w in options.items():
                key = (a+A, b+B, z+Z, c+C, max(g, G))
                nxt[key] = min(nxt.get(key, v+w), v+w)
        dp = nxt
    count = 0
    for (a, b, z, c, g), value in dp.items():
        floor = admissible(n, d, a, b, z, c)
        if floor is None:
            continue
        count += 1
        slack = value + unit*max(g, floor) - (coeff[h]+a*coeff[4]+b*coeff[5]+(d-8)*coeff[6])
        assert slack >= 0, (n, d, h, a, b, z, c, g, value, slack)

    # Cross-check the *number* of published multiset tests separately by
    # extracting coefficients from products of truncated geometric series.
    published = 0
    for r in {q[-1] for q in options} | {lower(d, i)-lower(d) for i in range(t+1)}:
        poly = Counter({(0, 0, 0, 0, 0): 1})
        for A, B, Z, C in sorted({q[:-1] for q in options if q[-1] <= r}):
            tmp = Counter()
            for (j, a, b, z, c), m in poly.items():
                for i in range(t-j+1):
                    tmp[j+i, a+A*i, b+B*i, z+Z*i, c+C*i] += m
            poly = tmp
        for (j, a, b, z, c), m in poly.items():
            if j == t and (f := admissible(n, d, a, b, z, c)) is not None and f <= r:
                published += m
    return count, published


def run():
    elementary()
    limits, coherent = regenerate()
    table, replay, checked = [], [], {}
    for n, s in product((15, 16, 17), range(4)):
        raw = PRICES[f"{n}{s}"]
        data = {tuple(map(int, k.split())): Fraction(v) for k, v in raw["incidences"].items()}
        local = list(map(Fraction, raw["local"]))
        assert len(local) == 8 and not local[-1] and local[5] >= 0
        unit = lcm(60, *(v.denominator for v in [*data.values(), *local]))
        x = {k: int(v*unit) for k, v in data.items()}
        coeff = [int(v*unit) for v in local]
        for keys, cost in limits[s].items():
            assert sum(x[key] for key in keys) <= cost*(unit//60), (n, s, keys, cost)
        tests, published = map(sum, zip(*(centres(n, d, b, x, coeff, unit)
                                         for d, b in TYPES if SHAPES[s][b])))
        checked[n, s] = local
        for empty, one in product(range(43-n), repeat=2):
            two = 42-n-empty-one
            if two < 0 or one+2*two+3*n != 97:
                continue
            # A two-contact row contributes twice in the centre sum.
            # Verify.py drops one copy of the nonnegative coefficient.
            full = sum(a*t for a, t in zip(local, (*SHAPES[s], one, 2*two, 28)))
            lower_bound = full - two*local[5]
            budget = Fraction(172-11*n, 4)+(0, 3 if n == 15 else 4, 3, 4)[s]-2*empty
            gap = lower_bound - budget
            assert full >= lower_bound and gap > 0, (n, s, empty, gap)
            row = (n, s, len(limits[s]), published, lower_bound, budget, gap)
            if empty == 0:
                replay.append(" ".join(map(str, row)))
            table.append((*row, empty, one, two, tests, len(coherent[s]), full, full-budget))
    assert replay == (SOURCE / "Replay.txt").read_text().splitlines()
    assert len(table) == 28
    assert [r[:2]+(r[7],) for r in table if r[6] == Fraction(1, 20)] == [(15, 3, 0)]
    assert min(r[6] for r in table) == Fraction(1, 20)
    assert min(r[-1] for r in table) == 1

    # Optional second proof. At N=15 drop the improved path allowance and
    # keep only the N=16 centre restrictions. Both use the same exterior
    # constraints, and the N=16 incidence and local prices already passed.
    fallback = []
    for row in table:
        n, s = row[:2]
        empty, one, two = row[7:10]
        local = checked[max(n, 16), s]
        full = sum(a*t for a, t in zip(local, (*SHAPES[s], one, 2*two, 28)))
        gap = full - (Fraction(172-11*n, 4)+(0, 4, 3, 4)[s]-2*empty)
        assert gap > 0, (n, s, empty, gap)
        fallback.append(gap)
    assert min(fallback) == Fraction(1, 26)
    print("N,shape,row_keys,centre_patterns,lower,budget,gap,empty,one,two,"
          "centre_DP,coherent_keys,full_lower,full_gap,fallback_gap")
    for row, gap in zip(table, fallback):
        print(*row, gap, sep=",")


if __name__ == "__main__":
    run()
