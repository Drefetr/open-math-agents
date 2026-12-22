"""Exact conflict and marked-link prices for the high-excess H=34 groups."""
import csv
import gzip
import hashlib
import io
import itertools
import json
from functools import lru_cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[1] / 'integration/round4/Reduced.csv.gz'
DIGEST = 'a1cdc8217b37ba43587d5a8f5b38d7ac86cebb12a2832192a4cf15c81bef241e'
DEGREES = (10, 11, 12, 13)
SCALE = 10**6
EQ = 18
RAW = EQ + 3
SIZE = RAW + 1 + 4*len(DEGREES)


@lru_cache(None)
def strong(d, b):
    """Doubled contact floor in integration/MiddleAudit.md."""
    cap = allowance = 0
    for j in range(1, 15-d):
        cap += j + 1
        cap -= j * cap % 2
        allowance = max(allowance, 2*(15 + int(j > 1))*(14-d-j)
                        + 2*b*j + (d-b)*cap)
    return max(0, 4*(66-d) - allowance)


@lru_cache(None)
def options(i, p, a):
    """Dominating triples (deficit, active singles, required conflicts)."""
    if i not in DEGREES:
        return [(0, 0, 0)]
    Y = i - p
    candidates = set()
    for z in range(min((17, 8, 3, 0)[i-10], a-p)+1):
        for s in range(min((14-i)*Y, a-p-z)+1):
            for t in range(min((14-i)*p, a-p-z-s)+1):
                n = max(0, s-Y) + max(0, t-p)
                C = 0
                if i == 11:
                    C = z*(z-1)//2 - z*z//3
                    C += max(0, z-3)*n
                    triples = max(0, s-2*Y) + max(0, t-2*p)
                    C += triples*max(0, (n+1)//2-1)
                if i == 12:
                    C = (z+n)*(z+n-1)//2
                candidates.add((2*z+s+t, t, C))
    best = []
    for l, t, C in sorted(candidates, key=lambda w: (-w[0], *w[1:])):
        if not any(tt <= t and cc <= C for _, tt, cc in best):
            best.append((l, t, C))
    return best


def types(a):
    # Active flag, exterior marked flag, bare degree, marked degree,
    # bare incidences to A, marked incidences to A.
    for b in range(6):
        for m in range(2):
            for h in range(8+m, 14-b):
                for p in range(b+1):
                    yield 1, 0, b, h, p, h-m
    for h in ((5,) if a == 32 else (5, 6)):
        for b in (range(1, 6) if a == 32 else range(6, 14-h)):
            for p in range(b+1):
                yield 0, 1, b, h, p, h
    for b in range(6, 14):
        for p in range(b+1):
            yield 0, 0, b, 0, p, 0


def rhs(a):
    return [67, a] + [0]*(EQ-2) + [44, 33-a, -1] + [0]*(SIZE-EQ-3)


def columns(a, Bcap):
    """Vertex columns only, each paired with its objective value."""
    for A, M, b, h, p, q in types(a):
        # L gives the number of edges in the link on q active positions.
        floor = 3*h + h % 2 - (h-q)*(h-1) if A else 0
        for target in ([0, *DEGREES] if b > p else [0]):
            v = {i: (b-p)*int(i == target) for i in DEGREES}
            eq = [1, A, A*(h-q)-M*h, p-A*b]
            eq += [v[i] - b*(b == i) for i in DEGREES]
            eq += [A*v[i] - p*(b == i) for i in DEGREES]
            eq += [(b == i)*v[j] - (b == j)*v[i]
                   for i, j in itertools.combinations(DEGREES, 2)]
            assert len(eq) == EQ
            for L in range(q*q//4+1):
                raw = 2*p*(b-1) + (2*b+h-1)*q
                raw -= max(floor, 2*L) + A*strong(b+h, b)
                base = eq + [A*(q-8), M, -M, raw]
                for l, t, C in options(b, p, a):
                    row = base.copy()
                    for i in DEGREES:
                        x = int(i == b)
                        row.extend((p*v[i]+x*(l-2*(a-p)), A*p*v[i]-x*t,
                                    x*l-q*v[i], 0 if Bcap is None else
                                    (L-A*p)*v[i]+x*(Bcap-C)))
                    yield row, A*p if Bcap is None else max(0, b-9)


def auxiliary():
    for j in range(len(DEGREES)):
        row = [0]*SIZE
        row[RAW] = -2
        row[RAW+1+4*j+2] = 1
        yield row, 0


def dot(a, b):
    assert len(a) == len(b) == SIZE
    return sum(x*y for x, y in zip(a, b))


def verify(a, Bcap, price):
    assert all(type(y) is int for y in price)
    assert max(price[EQ:]) <= 0
    assert all(dot(row, price) >= 0 for row, _ in auxiliary())
    count = 0
    for row, objective in columns(a, Bcap):
        assert dot(row, price) >= SCALE*objective
        count += 1
    bound = dot(rhs(a), price)
    print(a, '2B' if Bcap is None else 'X', count, 'vertex columns,',
          f'upper {bound}/{SCALE}')
    return bound // SCALE


def table():
    assert hashlib.sha256(SOURCE.read_bytes()).hexdigest() == DIGEST
    with gzip.open(SOURCE, 'rt') as f:
        data = [r for r in csv.DictReader(f) if int(r['H']) == 34 and int(r['E']) >= 44]
    assert len(data) == 72
    prices = json.loads((HERE/'High.json').read_text())
    out = io.StringIO()
    writer = csv.DictWriter(out, list(data[0])+['Bcap', 'Xcap', 'retained',
                                                'reason', 'certificate'], lineterminator='\n')
    writer.writeheader()
    for a in (32, 33):
        first, second = prices[str(a)]
        cap = verify(a, None, first)//2
        limit = verify(a, cap, second)
        for r in data:
            if int(r['a']) != a:
                continue
            E, D, e = (int(r[k]) for k in ('E', 'D', 'e'))
            assert 44 <= E <= e <= D
            assert D-e <= (5 if a == 32 else 6)
            assert int(r['Xmin']) > limit
            writer.writerow(dict(r, Bcap=cap, Xcap=limit, retained=0,
                                 reason='pure conflicts', certificate=f'High.{a}'))
    assert set(r['a'] for r in data) == {'32', '33'}
    return out.getvalue()


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    assert table().encode() == (HERE/'High.csv').read_bytes()
    print('Verified 72 high-excess records')
