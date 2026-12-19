"""Strict parent cuts before signing at original H0=33, a=31. See Order31.md."""
import csv
import io
import json
import sys
from copy import copy
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'round3'))
from Three import local, read, roots, standard, strengthen
from Cycle import bipartite, cycle
from Layer import compute, reprice


def positive(M, threshold, width):
    assert threshold in (2, 3, 4)
    reprice(M, M.cols, 0, threshold)
    M.rhs['q4'] = 8
    for v, _, c in M.cols:
        if v[0] == 'vertex' and v[2] >= 6:
            _, d, b, _, _, _, _, j, _ = v
            c['q4'] = int(d - b - j >= 4)
    if width:
        # Keep the complete starter score as a necessary lower bound.
        M.rhs['allow'] = M.target
        M.cols = [(v, 100 * (v[1] + v[2]) if v[0] == 'vertex' else 0, dict(c, allow=z))
                  for v, z, c in M.cols]
        M.target = 136000
    M.keys = sorted(set(M.rhs).union(*(set(c) for _, _, c in M.cols)), key=str)


def table():
    assert __debug__
    local()
    ids = {(int(r['a']), int(r['e0']), int(r['D0'])): int(r['id'])
           for r in read('Original5') if 383 <= int(r['id']) <= 388}
    assert ids == {(31, 18, d): 365 + d for d in range(18, 24)}
    caps = {(int(r['a']), int(r['e']), int(r['D'])): int(r['W_cap']) for r in read('Layer')}
    assert max(caps[k] for k in ids) <= 1374 and caps[31, 18, 23] <= 1366

    book = json.loads((HERE / 'Order31.json').read_text())
    values = {}
    for U, tests in [
        (1374, ['other', 'triangle', 'lambda3', 'lambda4', 'width']),
        (1366, ['cycle']),
        (1360, ['lambda2']),
    ]:
        base = standard(roots(0, U, 31, 31, 16, 22))
        for test in tests:
            # Both reprice and the extra rows can mutate coefficient maps.
            M = copy(base)
            M.eq, M.rhs = base.eq.copy(), base.rhs.copy()
            M.cols = [(v, z, c.copy()) for v, z, c in base.cols]
            if test in ('other', 'triangle'):
                tri = int(test == 'triangle')
                strengthen(M, tri, e=18, cap=6)
                M.rhs['cutmax'] = -5
                bipartite(M, tri)
            elif test == 'cycle':
                cycle(M)
            else:
                if test == 'lambda2':
                    assert all(values['width'][k] < 200 * 10**8 for k in ids)
                positive(M, 2 if test == 'width' else int(test[-1]), test == 'width')
            assert len(M.keys) == len(set(map(str, M.keys)))
            vals = compute(M, book[test])
            values[test] = {k: vals[k] for k in ids if test != 'cycle' or k[2] == 23}
            bound = max(values[test].values())
            print('Order31', U, test, bound, flush=True)
            assert bound < (200 * 10**8 if test == 'width' else 0)
            del M
        del base
    assert set(values) == set(book)
    out = io.StringIO()
    w = csv.writer(out, lineterminator='\n')
    w.writerow(['id', 'a', 'e0', 'D0', *values, 'outcome'])
    for k in sorted(ids):
        w.writerow([ids[k], *k, *(vals.get(k, '') for vals in values.values()), 'excluded'])
    return out.getvalue()


if __name__ == '__main__':
    result = table()
    path = HERE / 'Order31.csv'
    if '--write' in sys.argv:
        path.write_text(result)
    assert result == path.read_text()
    print(result, end='')
