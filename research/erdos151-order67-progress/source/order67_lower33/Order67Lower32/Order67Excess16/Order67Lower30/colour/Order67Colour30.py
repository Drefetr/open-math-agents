"""Replay integer prices for the colourable H=30 width and deletion bounds.
Place this file and Order67Colour30Prices.json in order67_lower or set
ORDER67_LOWER to the directory containing Order67Lower.py and Order67Colour29.py.
Use --fit only to construct replacement prices. Python assertions must be enabled.
"""
import argparse
import json
import os
import sys
from pathlib import Path

if not __debug__:
    raise SystemExit("Run with Python assertions enabled")
HERE = Path(__file__).resolve().parent
sys.path.insert(0, os.environ.get('ORDER67_LOWER', str(HERE)))
import Order67Lower as base
from Order67Colour29 import FLOORS

PRICES = HERE / 'Order67Colour30Prices.json'
MU = 55
CASES = [
    (None, 1386, 0, 55),
    (1384, 1384, 0, 55),
    (1356, 0, 0, 55),
    (1360, 0, 1, 55),
    (1362, 0, 2, 55),
    (1366, 0, 3, 55),
    (1368, 0, 4, 55),
    (1372, 0, 5, 55),
    (1374, 0, 6, 55),
    (1378, 0, 7, 55),
    (1382, 0, 8, 55),
]

H = 30
base.T12.update(FLOORS)
base.compare.cache_clear()


def system(limit=None):
    M = base.System(H, 'colour', mu=MU)
    for v, _, c in M.cols:
        if v[0] == 'vertex':
            _, d, b, t, k, a = v
            if b == d == 12:
                c['priv', (12, t, a, 1), 3, 2] = 12*(H-t-1) - 492
            if limit is None:
                continue
            h = d-b
            w = b+d
            c['cap'] = -w
            gain = max(0, (24 if b >= 6 else 18) - w)
            c['low_gain'] = (b-t)*gain + h*max(0, 18-w)
            c['pure_gain'] = t*gain
            if b < 6 or b == d:
                delta = (h-2)//k + 1 if k else 0
                edges = min((h-k)**2//4, k*(h-k-delta)//2)
                required = 4*base.T12[66-d+k] + 36*d - 34*k + 12*t - 2*edges
                c['low_gain' if b < 6 else 'pure_gain'] -= max(0, (required-limit+1)//2)
        elif v[0] == 'bare':
            _, x, y = v
            for p, q in ((x, y), (y, x)):
                if p[0] == 12 and p[3]:
                    ell = q[0] - q[1]
                    c['priv', p, 3, 2] += 6*ell - 2*max(0, 2-ell)
    if limit is not None:
        M.rhs['cap'] = -limit
    keys = set(M.rhs)
    for v, s, c in M.cols:
        keys.update(c)
    M.keys = sorted(keys, key=lambda x: (x not in M.eq, str(x)))
    return M


def model(limit, width, j, mu=MU):
    M = system(limit)
    J = []
    for v, s, c in M.cols:
        if v[0] == 'vertex':
            d,b = v[1:3]
            s = d+b if width else -base.compare(d,b,mu)
        J.append((v,s,c))
    M.cols = J
    M.target = width if width else 2*mu*j
    return M


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fit', action='store_true')
    args = parser.parse_args()
    T = base.propagate({(10,37):101, (10,38):110, (10,39):119,
                        (11,47):168, (12,51):178, (12,58):261})
    assert all(base.T12[n] <= T[12][n] for n in range(53,67))
    prices = {} if args.fit else json.loads(PRICES.read_text())
    for limit,width,j,mu in CASES:
        name = str((limit,width,j,mu))
        print(name, end=' ', flush=True)
        M = model(limit, width, j, mu)
        if args.fit:
            prices[name] = M.fit()
        M.verify(prices[name])
    if args.fit:
        PRICES.write_text(json.dumps(prices, sort_keys=True, separators=(',',':'))+'\n')
