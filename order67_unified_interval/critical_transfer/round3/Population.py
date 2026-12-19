"""Rebuild the columns and audit each rational certificate, standard library only."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
import itertools as it
import csv
import sys

if not __debug__:
    raise RuntimeError("Assertions required")
labels = list(it.combinations(range(5), 2))
small = defaultdict(list)


def read(path):
    with open(path, newline="") as src:
        rows = csv.reader(src)
        assert next(rows) == "M d8 d9 d h k p slack".split()
        for row in rows:
            M, a, b, d, h, k, p, s = map(int, row)
            small[M, a, b].append((d, h, k, p, s))


def large():
    for d in range(10, 13):
        for q in range(d + 1):
            L = d - q
            best = {}
            for t in range(10, [20, 26, 31][d - 10] + 1):
                for h in range(2 * q, (d - 4) * q + 1):
                    miss = 4 * L - 2 * t + h
                    if not 0 <= miss <= 2 * L:
                        continue
                    if q:
                        r = (h + q - 1) // q
                        if t > r + min(d - 1 - r, q - 1) * (d - 4) + max(0, d - r - q) * 4:
                            continue
                    for j in range(q * q // 4 + 1):
                        cut = h - 2 * j
                        if not 0 <= cut <= min(q * L, 4 * L):
                            continue
                        pf = max(0, L - miss - cut)
                        s = max(
                            513, 488 + 1680 * (d - 8) - 104 * t - 276 * L + 66 * miss + 22 * cut
                        )
                        best[pf] = min(best.get(pf, 10**6), s)
            for p, s in best.items():
                yield d, q, p, s


big = list(large())


def cases(M):
    E = 2 * M - 200
    for c, r, u in it.product(range(E // 2 + 1), range(E // 3 + 1), range(E // 4 + 1)):
        b = E - 2 * c - 3 * r - 4 * u
        a = 25 - b - c - r - u
        if min(a, b) >= 0:
            yield a, b, c, r, u


@lru_cache(None)
def split(k):
    return [(x, y, k - x - y) for x in range(k + 1) for y in range(k + 1 - x)]


def allcols(M, pop):
    a, b, c, r, u = pop
    out = [set() for _ in range(5)]

    def emit(d, h, k, p, s):
        if not pop[d - 8]:
            return
        for counts in split(k):
            near = (d - h, h - k, *counts)
            if any(v + (d == i + 8) > n for i, (v, n) in enumerate(zip(near, pop))):
                continue
            if sum(i * v for i, v in enumerate(near)) > [14, 13, 12, 10, 4][d - 8]:
                continue
            out[d - 8].add((near, p, s))

    for d, h, k, p, s in small[M, a, b]:
        emit(d, h, k, p, s)
    for d, q, p, s in big:
        if not pop[d - 8] or d - q > a:
            continue
        for k in range(max(0, q - b), min(q, c + r + u - 1) + 1):
            emit(d, q, k, -p, s)
    return [sorted(rows) for rows in out]


def check(M, pop, rows, reason, proof):
    budget = 1524 * (2 * M - 200) - 760 * 25 - 312
    if reason == "cap":
        assert M == 114 and not proof
        return
    if reason == "high_degree":
        assert M == 108 and pop == (9, 16, 0, 0, 0) and not proof
        return
    if reason == "empty":
        (d,) = map(int, proof)
        assert 8 <= d <= 12 and pop[d - 8] and not rows[d - 8]
        return
    assert all(not n or R for n, R in zip(pop, rows))
    if reason == "price":
        scale, *prices = map(int, proof)
        assert scale > 0 and len(prices) == 11 and prices[-1] >= 0
        table = [[0] * 5 for _ in pop]
        for (i, j), val in zip(labels, prices[:10]):
            table[i][j], table[j][i] = val, -val
        total = 0
        for i, (count, R) in enumerate(zip(pop, rows)):
            if count:
                total += count * min(
                    scale * s - sum(v * f for v, f in zip(near, table[i])) - prices[-1] * p
                    for near, p, s in R
                )
        assert total > scale * budget
        return
    # Exhibit a feasible fractional weighting in the remaining relaxation.
    assert reason == "open"
    flat = [(i, *item) for i, R in enumerate(rows) for item in R]
    mass = [0] * 5
    incidence = [[0] * 5 for _ in pop]
    cost = credit = 0
    for term in proof:
        index, amount = term.split("@")
        w = Fraction(amount)
        assert w > 0 and 0 <= int(index) < len(flat)
        i, near, p, s = flat[int(index)]
        mass[i] += w
        cost += w * s
        credit += w * p
        for j, v in enumerate(near):
            incidence[i][j] += v * w
    assert tuple(mass) == pop and cost <= budget and credit >= 0
    assert all(incidence[i][j] == incidence[j][i] for i, j in labels)


def replay(path, certificate):
    read(path)
    with open(certificate, newline="") as f:
        data = csv.reader(f)
        assert next(data) == "M E_Q d8 d9 d10 d11 d12 reason certificate".split()
        for M in range(108, 115):
            counts = Counter()
            survivors = set()
            for pop in cases(M):
                row = next(data)
                assert len(row) == 9 and tuple(map(int, row[:7])) == (M, 2 * M - 200, *pop)
                rows = allcols(M, pop) if M < 114 else []
                check(M, pop, rows, row[7], row[8].split())
                counts[row[7]] += 1
                if row[7] == "open":
                    survivors.add(pop)
            if M == 108:
                old = Path(__file__).resolve().parents[2]/"simultaneous_selection"/"transition"/"Population16.csv"
                with old.open() as src:
                    was = {tuple(map(int,r[1:6])) for r in csv.reader(src) if r[0]=="25" and r[6]=="open"}
                assert len(was) == 29 and len(survivors) == 9 and survivors < was
            print(M, sum(counts.values()), dict(counts))
        assert next(data, None) is None


if __name__ == "__main__":
    replay(sys.argv[1], Path(__file__).with_name("Populations.csv"))
