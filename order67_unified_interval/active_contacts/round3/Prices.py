"""Exact upper prices. Only 'discover' uses scipy. All checks use integers."""
import csv
from functools import cache
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
PAIRS = list(combinations(range(5), 2))
SCALE = 10**6
if not __debug__:
    raise RuntimeError("Assertions required")


def profiles(folder, B):
    current = None
    for line in (folder / f'g{B}').read_text().splitlines():
        if line.startswith('H'):
            if current:
                yield current
            C, *p = map(int, line.split()[1:])
            rows = []
            current = C, tuple(p), rows
        else:
            i, *h = map(int, line.split())
            rows.append((i, tuple(h)))
    yield current


@cache
def floor(B, q):
    # Safe q-subset of the exterior. Add later terms at the necessary
    # minimum weight of the last member of the cheapest s-subset.
    costs = [0]*5 + [7-B, 11-max(0, B-1), 13-B, 16-B, 18-B,
                     21-B, 22-B, 24-B, 25-B]
    if B == 2:
        costs[5:9] = [6, 11, 14, 17]
    if B <= 1:
        costs[6:9] = [12-B, 15, 18]
    val = max((costs[s] + (q-s)*((costs[s]+s-1)//s)
               for s in range(1, q+1)), default=0)
    if B == 0 and q >= 10:
        val = max(val, 3*q-5)
    return val


@cache
def demand(B, i, d, pure, J):
    q = d-i
    w = max(floor(B, q), 25-i-i*(13-q))
    if pure and d in (12, 13):
        # J counts internal bare incidences from active anchors.
        w = max(w, 2*(25-i)-(6+2*q if d == 12 else q)-2*J)
        if B == 0 and q >= 7:
            w = max(w, 3*q-5)
    return w


def histogram_rows(B, p, rows, extra=0):
    # Exterior edges all bare. The last class has common weight 4+extra.
    assert p[4] <= 2 and (not extra or p[4] == 1)
    rows = list(rows)
    if p[4]:
        for q in range(0, 10):
            for ls in combinations_with_replacement(range(4), q):
                h = tuple(ls.count(i) for i in range(4))
                if all(x <= y for x, y in zip(h, p)):
                    rows.append((4, h))
    for i, h in rows:
        for v in range(1 + p[4] - (i == 4)):
            h5 = h + (v,)
            q = sum(h5)
            k = i + extra*(i == 4)
            d = k+q
            if not 6 <= d <= 13:
                continue
            w = sum(j*x for j, x in enumerate(h5)) + extra*v
            if w < demand(B, k, d, k < 5, B):
                continue
            if i == 4:
                ls = [j for j in range(4) for _ in range(h[j])] + [4+extra]*v
                if any(sum(ls[:s]) < floor(B, s) for s in range(5, q+1)):
                    continue
            balance = tuple(h5[y]*(i == x)-h5[x]*(i == y) for x, y in PAIRS)
            yield (i, *h5), balance, max(0, d-9)


def discover(p, items):
    import numpy as np
    from scipy.optimize import linprog
    if not items:
        return [0]*10
    A = [[int(i == t[0]) for i in range(5)] + list(b) for t, b, _ in items]
    # A bounded dual is enough. No status or objective is trusted.
    opt = linprog(list(p)+[0]*10, A_ub=np.negative(A),
                  b_ub=[-x for _, _, x in items], bounds=(-1000, 1000))
    return [round(SCALE*x) if p[i]*p[j] else 0 for (i,j),x in zip(PAIRS,opt.x[5:])]


def check(p, items, prices):
    assert len(prices) == 10
    maxima = [[] for _ in p]
    for t, b, x in items:
        maxima[t[0]].append(SCALE*x - sum(a*z for a, z in zip(b, prices)))
    if any(n and not m for n, m in zip(p, maxima)):
        return -1
    return max(-1, sum(n*max(m, default=0) for n, m in zip(p, maxima))//SCALE)


def histograms(folder, discover_prices=False):
    price_path = HERE / 'Prices.csv'
    given = {}
    if not discover_prices:
        with price_path.open() as f:
            for row in list(csv.reader(f))[1:]:
                b, *v = map(int, row)
                key = b, tuple(v[:5]), v[5]
                assert key not in given
                given[key] = v[6:]
    cert = []
    for B in (0, 1, 2):
        seen = set()
        for C, p, rows in profiles(folder, B):
            assert C == sum(j*x for j, x in enumerate(p)) <= 109-2*B
            assert sum(p) == 42 and p not in seen
            seen.add(p)
            caps = {}
            for extra in range(2 if p[4] == 1 else int(p[4] <= 2)):
                items = list(histogram_rows(B, p, rows, extra))
                if discover_prices:
                    v = discover(p, items)
                else:
                    v = given.pop((B, p, extra))[:-1]
                upper = check(p, items, v)
                caps[extra] = upper
                cert.append([B, *p, extra, *v, upper])
            yield B, C, p, caps
        print('Weighted', B, len(seen), 'minimum', min(sum(j*x for j,x in enumerate(p)) for p in seen))
    assert not given
    target = price_path if discover_prices else folder / 'Prices.csv'
    with target.open('w') as f:
        out = csv.writer(f, lineterminator='\n')
        out.writerow(['B', 'p0', 'p1', 'p2', 'p3', 'p4plus', 'extra'] + [f'w{i}{j}' for i,j in PAIRS]+['cap'])
        out.writerows(cert)
    if not discover_prices:
        assert target.read_bytes() == price_path.read_bytes()
    print('Integer histogram certificates', len(cert))


# (scale, price of k, price of kq-w, price of J).
RATES = [(1,0,0,0), (8,30,3,0), (8,10,1,0), (7,30,3,0),
         (7,10,1,0), (9,10,1,2), (11,7,1,2), (11,8,1,2),
         (10,10,1,2), (12,7,1,2), (9,8,1,2), (6,7,1,0),
         (8,10,1,2), (7,10,1,2), (10,8,1,2), (10,7,1,2)]


@cache
def intercept(B, pure, scale, slope, g, j):
    assert scale > 0 and g >= 0 and j >= 0
    values = []
    for d in range(6 if pure else 11, 14):
        cap = {10:7, 11:6, 12:5, 13:4}.get(d, d) if pure else d
        x = max(0, d-9) if pure else 0
        for i in range(cap+1):
            for J in range(B+1 if pure else 1):
                w = demand(B, i, d, pure, J)
                values.append(scale*x + g*(i*(d-i)-w) - slope*i - j*J)
    return max(values)


@cache
def scalar(B, K, n):
    prices = []
    for index, r in enumerate(RATES):
        scale, slope, g, j = r
        total = (42-n)*intercept(B, True, *r) + n*intercept(B, False, *r)
        total += slope*K + j*8*B
        prices.append((total//scale, index))
    return min(prices)


if __name__ == '__main__':
    assert sys.argv[1] == 'discover'
    list(histograms(Path(sys.argv[2]), True))
