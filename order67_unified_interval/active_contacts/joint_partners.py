"""X = 76 elimination using the pinned 0510b76 integer projection."""
from collections import defaultdict
import csv
import gzip
import hashlib
import io
import json
from pathlib import Path
import sys

from contacts import BASE
from partners import Ledger, ceil, coefficients, score, stronger
from verify import deletion_table


DIGEST = '6dc5296dd3033237c007e91a62212baef2a0a264a1d0ca675656d7237ca61dfb'


def inputs(path):
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == DIGEST
    rows = csv.DictReader(io.StringIO(gzip.decompress(raw).decode()))
    table = [{k: int(v) for k, v in row.items()} for row in rows]
    assert len(table) == 43332
    with (BASE/'paired_bounds.csv').open() as f:
        costs = {(int(r['H']), int(r['a']), int(r['E'])): r for r in csv.DictReader(f)}
    return table, costs


def key(row):
    return row['H'], row['a'], row['E']


def verify(data, cases, prices):
    assert {a for H, a, E in cases} == set(range(29, 33))
    assert len(cases) == 7 and set(prices) == {f'{H},{a},{E}' for H, a, E in cases}
    for a in range(29, 33):
        C = Ledger(data, a)
        C.rhs.update(maxC=0, pureCase=0, oneRoot=8*(2*(67-a)-20), odd=1)
        for w in range(540, 1201, 20):
            C.rhs[f'solo{w}'] = w
        for i, tag in enumerate(C.tags):
            if tag[0] != 'v':
                continue
            _, d, b, k, p, q, _ = tag
            for name, v in coefficients(a, d, b, k, p, q).items():
                if v and not name.startswith('pair'):
                    C.rows[name].append((i, v))
            if (k and d < 13) or (not k and d == b and b < 9):
                C.rows['odd'].append((i, 1))
            if k:
                C.rows['gap'].append((i, 13-b-k))
        for (H, a1, E), shortfalls in sorted(cases.items()):
            if a1 != a:
                continue
            assert H+a == 67 and E in (44, 46)
            C.rhs['gap'] = 6 if E == 44 else 0
            assert min(shortfalls) >= E+C.rhs['gap']
            for name in list(C.rows):
                if name.startswith('tight'):
                    del C.rows[name]
            vectors = prices[f'{H},{a},{E}']
            assert len(vectors) == 2
            for common, y in zip((True, False), vectors):
                if not common:
                    assert not any(k.startswith(('solo', 'oneRoot')) for k in y)
                    for i, tag in enumerate(C.tags):
                        if tag[0] == 'v':
                            for name, v in stronger(a, E, *tag[1:-1]).items():
                                if v and name in y:
                                    C.rows[name].append((i, v))
                else:
                    assert not any(k.startswith('tight') for k in y)
                assert not any(k.startswith(('few', 'pair')) for k in y)
                line = C.evaluate(E, y)
                assert all(ceil(score(line, H, D, 0, None)) >= 77 for D in shortfalls)
    print('Verified both branches of all seven parity groups')


def replay(data, path, write=False):
    table, costs = inputs(path)
    cases = defaultdict(set)
    for row in table:
        if row['X'] > 76:
            continue
        entry = costs[key(row)]
        assert int(entry['X_min']) >= 76
        if int(entry['X_min']) > 76 or not (row['near'] & (1 << (76-67))):
            continue
        assert min(int(entry[k]) for k in ('c5_11', 'c12_up')) >= 77
        cases[key(row)].add(row['D'])
    verify(data, cases, json.loads((BASE/'Parity.json').read_text()))

    kept = defaultdict(list)
    for row in table:
        lo = max(77, row['X'], int(costs.get(key(row), {}).get('X_min', 0)))
        while lo <= 80 and not (row['near'] & (1 << (lo-67))):
            lo += 1
        if lo <= row['Xmax']:
            kept[key(row)].append((row['D'], lo, row['Xmax']))
    out = io.StringIO()
    w = csv.writer(out, lineterminator='\n')
    w.writerow(['H', 'a', 'E', 'states', 'records', 'X_min', 'X_max'])
    for k, rows in sorted(kept.items()):
        D, lo, hi = zip(*rows)
        w.writerow([*k, len(set(D)), len(rows), min(lo), max(hi)])
    f = BASE/'partner_join.csv'
    if write:
        f.write_text(out.getvalue())
    else:
        assert f.read_text() == out.getvalue()
    print(len(kept), 'groups,', sum(len(set(r[0] for r in rows)) for rows in kept.values()),
          'states,', sum(map(len, kept.values())), 'records')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    source = Path(sys.argv[1]) if len(sys.argv) > 1 else BASE.parent/'integration/Residual.csv.gz'
    replay(deletion_table(), source)
