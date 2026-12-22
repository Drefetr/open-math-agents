"""Verify the colourable H=29 cases. Use --fit only to regenerate prices."""
from pathlib import Path
import argparse
import json

import Order67Lower as base

HERE = Path(__file__).resolve().parent
FLOORS = dict(enumerate((178, 190, 201, 213, 225, 237, 250, 261), 51))


def cases():
    # j is the guaranteed size of an independent deletion family.
    # r is an upper bound on the number of never-minority marked edges.
    for j, r in enumerate((0, 2, 5, 9, 14, 20, None)):
        for branch in (('full', 'long', 'short') if j < 3 else ('all',)):
            yield j, r, branch


def system(j, r, branch):
    H = 29
    M = base.System(H, 'colour', r=r, drop=j, mu=53)
    if branch in ('long', 'short'):
        M.rhs['rare'] = 2
        M.rhs['short'] = int(branch == 'short')
        if branch == 'long':
            M.eq.add('short')
    for v, _, c in M.cols:
        if v[0] == 'vertex':
            _, d, b, t, k, a = v
            h = d - b
            if r == 0 and (h in (2, 3) or (h == 4 and k == 3)):
                c['miss'] = -1
            if b < 6 and branch in ('long', 'short'):
                c['rare'] = min(2, max(0, 3 - t))
                c['short'] = int(d <= 10)
            if b == d == 12:
                p = (b, t, a, 1)
                c['priv', p, 3, 2] = 12 * (H - t - 1) - 492
                if branch == 'full':
                    c['clip', p] = 4 * (H - t - 1) - 168
        elif v[0] == 'bare':
            _, x, y = v
            for p, q in ((x, y), (y, x)):
                if p[0] == 12 and p[3]:
                    ell = q[0] - q[1]
                    c['priv', p, 3, 2] += 6 * ell - 2 * max(0, 2 - ell)
    keys = set(M.rhs)
    for _, _, c in M.cols:
        keys.update(c)
    assert M.eq <= keys
    M.keys = sorted(keys, key=lambda x: (x not in M.eq, str(x)))
    return M


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fit', action='store_true')
    args = parser.parse_args()
    base.T12.update(FLOORS)
    base.compare.cache_clear()
    T = base.propagate({(10, 37): 101, (10, 38): 110, (10, 39): 119,
                        (11, 47): 168, (12, 51): 178, (12, 58): 261})
    assert all(base.T12[n] <= T[12][n] for n in range(53, 67))
    gaps = []
    for j, r, branch in cases():
        M = system(j, r, branch)
        path = HERE / 'prices' / f'29_colour{j}_{branch}.json'
        print(path.name, end=' ', flush=True)
        P = M.fit() if args.fit else json.loads(path.read_text())
        upper = M.verify(P, strict=not args.fit)
        gaps.append(upper)
        if args.fit and upper < 0:
            path.parent.mkdir(exist_ok=True)
            path.write_text(json.dumps(P, indent=1, sort_keys=True) + '\n')
    print(len(gaps), 'cases, maximum upper numerator', max(gaps),
          'at scale', base.SCALE)
    assert max(gaps) < 0


if __name__ == '__main__':
    main()
