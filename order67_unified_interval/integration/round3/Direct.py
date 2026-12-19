"""Independent Venn count for the CrossingHall pair and triple inequalities."""
import csv
from itertools import combinations_with_replacement, product
from pathlib import Path

from CrossingHall import floor


def audit(row):
    a, zero, U, V, *prices = row
    R, g, t, s, C, *reserves, b = prices[5:]
    F = {d: floor(a, d, U, V) for d in range(8, 14)}
    assert V > 0
    checked = 0
    for k in [2, 3]:
        for ds in combinations_with_replacement(range(8, 13), k):
            for marked in range(1 << k):
                j = marked.bit_count()
                rhs = 60*(sum(prices[d-8] for d in ds) + j*g - R)
                limit = a-k+(j if j >= 2 else 0)
                for trip in range(1 if k == 2 else min(ds)+1):
                    left = rhs-60*trip*(U+2*V)
                    if left <= 0:
                        break
                    stop = (left + 60*V-1)//(60*V)
                    if sum(ds)-2*trip-stop+1 > limit:
                        continue
                    # Pair-only cells indexed by the omitted contact for k=3.
                    for pairs in product(range(stop), repeat=1 if k == 2 else 3):
                        eta = sum(pairs)+2*trip
                        if sum(pairs) >= stop or sum(ds)-eta > limit:
                            continue
                        singles = [d-trip-sum(pairs)+(pairs[i] if k == 3 else 0)
                                   for i, d in enumerate(ds)]
                        if min(singles) < 0:
                            continue
                        checked += 1
                        M = sum(v for i, v in enumerate(singles) if marked >> i & 1)
                        loss = 60*(V*eta+U*trip)+24*V*M
                        if loss >= rhs:
                            continue
                        for i, d in enumerate(ds):
                            value = 0
                            for mask in range(1, 1 << k):
                                h = mask.bit_count()
                                if mask >> i & 1 or d+h > 13:
                                    continue
                                if k == 3 and (not zero or (j >= 2 and h > 1)):
                                    continue
                                chosen = [l for l in range(k) if mask >> l & 1]
                                if (marked >> i & 1) and marked & mask:
                                    continue
                                if any(trip+pairs[0 if k == 2 else 3-i-l] > 1 for l in chosen):
                                    continue
                                cost = sum((U+V)*(13-ds[l]) for l in chosen) - (h-1)*V
                                due = (60//(13-d))*(F[d+h]-F[d]-cost)
                                if k == 2 and not zero and eta == 1 and ds[1-i] >= 9:
                                    due = min(due, 60*reserves[ds[1-i]-9])
                                value = max(value, due)
                            loss += value
                        assert loss >= rhs, (row, ds, marked, trip, pairs, loss, rhs)
    return checked


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    with Path(__file__).with_name('CrossingHall.csv').open() as f:
        reader = csv.reader(f)
        next(reader)
        print(sum(audit(list(map(int, row))) for row in reader), 'direct Venn checks')
