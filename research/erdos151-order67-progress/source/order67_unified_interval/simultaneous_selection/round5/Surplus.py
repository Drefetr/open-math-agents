"""Price simultaneous comparisons over every starter threshold. See Surplus.md."""
import csv
import io
import json
import sys
from copy import copy
from functools import cache
from itertools import combinations_with_replacement
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'round3'))
from Three import read, roots, standard
from Layer import compute, reprice
from Simultaneous import effective

ORDERS = range(26, 31)
PRICES = ((0, 2800), (0, 3200), (1, 1400), (1, 1800))
Q = (0, 0, 0, 0, 2, 2, 3, 4)


def shift(a, active, i):
    return (a - 28) * (300 if active else -3050) if i else 0


@cache
def local(a, f, b, h, r, j, lam, cycle):
    q = h - j
    out = {}
    for i, p in PRICES:
        if f:
            if cycle and q == 5:
                assert (b, h, r, j) == (0, 13, 0, 8)
                out[i, p] = max(
                    sum(effective(a, f, count, 8, r, j, 0, 16)[i] for count in counts)
                    for counts in combinations_with_replacement(range(4), 3) if sum(counts) <= 7)
            else:
                out[i, p] = 3 * effective(a, f, b, h, r, j, 0, 16)[i]
            continue

        # A real cycle end can have either bit in each exterior selection.
        vals = []
        for t in range(q + 1):
            value = effective(a, f, b, h, r, j, t, 16)[i]
            if cycle and j and q >= 2:
                value = max(value,
                            effective(a, f, b, h-1, r, j-1, t, 16)[i],
                            effective(a, f, b+1, h-1, r+1, j-1, t, 16)[i])
            vals.append(value - p * t)
        if lam:
            total = 3 * max(vals)
        else:
            total = max(sum(vals[t] for t in ts)
                        for ts in combinations_with_replacement(range(q+1), 3) if sum(ts) == q)
        out[i, p] = total + p * q + (2 * p * min(lam, Q[q]) if b >= 6 else 0)
    return out


@cache
def grouped(f, b, h, r, j, lam, cycle, first):
    orders = range(first, 31)
    costs = [local(a, f, b, h, r, j, lam, cycle) for a in orders]
    return {(i, p): max(z[i, p] - shift(a, f, i) for a, z in zip(orders, costs))
            for i, p in PRICES}


def model(base, lam, cycle, first):
    assert lam in (0, 2, 3, 4)
    M = copy(base)
    M.eq, M.rhs = base.eq.copy(), base.rhs.copy()
    reprice(M, base.cols, 0, lam)
    old, M.cols = M.cols, []
    if cycle:
        M.rhs.update(g5=1, ext5=5)
    for v, z, original in old:
        c = original
        if v[0] == 'vertex':
            _, d, b, _, k, f, r, j, _ = v
            h, q = d-b, d-b-j
            c = original.copy()
            if cycle:
                if f and (q not in (0, 1, 2, 5) or 13-d > 2 or (q == 5 and k > 6)):
                    continue
                if not f and j > 3:
                    continue
                c['g5'] = int(f and q == 5)
                c['ext5'] = int(not f and j > 0 and q >= 2)
            if b >= 6:
                c['q4'] = int(Q[q] >= lam) if lam else -int(Q[q] > 0)
            for key, val in grouped(f, b, h, r, j, lam, cycle, first).items():
                c[key] = val
        if v[0] == 'cut':
            a = v[1]
            c = original.copy()
            c['q4'] = 23-a if lam else a-24
            for i, p in PRICES:
                c[i, p] = (a * shift(a, 1, i) + (67-a) * shift(a, 0, i)
                           - 2 * p * (a-24) * lam)
        M.cols.append((v, z, c))
    M.keys = sorted(set(M.rhs).union(*(set(c) for _, _, c in M.cols)), key=str)
    assert len(M.keys) == len(set(map(str, M.keys)))
    return M


def table():
    assert __debug__
    with (HERE.parent / 'round3' / 'Parents.csv').open() as handle:
        ids = {(int(r['a']), int(r['e0']), int(r['D0'])): int(r['id'])
               for r in csv.DictReader(handle) if int(r['open']) and int(r['a']) in ORDERS
               and int(r['D0']) - int(r['e0']) <= 7}
    caps = {(int(r['a']), int(r['e']), int(r['D'])): int(r['W_cap']) for r in read('Layer')}
    assert all(16 <= e <= 20 and e <= d < a and caps[a, e, d] <= 1380 for a, e, d in ids)
    book = json.loads((HERE / 'Surplus.json').read_text())
    values = {}
    used = set()
    for first in (26, 28, 30):
        width = 1378 if first == 30 else 1380
        assert all(caps[k] <= width for k in ids if k[0] >= first)
        base = standard(roots(0, width, first, 30, 16, 22))
        for cycle in (0, 1):
            for lam in ((0, 2, 3, 4) if first == 26 else (0,)):
                name = ('cycle' if cycle else 'bip') + str(lam)
                price = name + '_' + str(first)
                M = model(base, lam, cycle, first)
                results = compute(M, book[price])
                used.add(price)
                group = {k: results[k] for k in ids
                         if (not cycle or k[2]-k[1] >= 5) and (lam or first <= k[0] < first+2)}
                values.setdefault(name, {}).update(group)
                largest = max(group.values())
                print('Surplus', price, largest, flush=True)
                assert largest < 0
                del M
        del base
    assert used == set(book)
    for name, vals in values.items():
        assert set(vals) == {k for k in ids if name.startswith('bip') or k[2]-k[1] >= 5}
    out = io.StringIO()
    w = csv.writer(out, lineterminator='\n')
    w.writerow(['id', 'a', 'e0', 'D0', *values, 'outcome'])
    for k in sorted(ids):
        w.writerow([ids[k], *k, *(vals.get(k, '') for vals in values.values()), 'excluded'])
    return out.getvalue()


if __name__ == '__main__':
    result = table()
    path = HERE / 'Surplus.csv'
    if '--write' in sys.argv:
        path.write_text(result)
    assert result == path.read_text()
    print('Excluded', len(result.splitlines()) - 1, 'original IDs')
