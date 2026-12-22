"""Recheck every H34 cell surviving Trial, without either repair-credit row."""
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import gzip
import json
import sys

if not __debug__:
    raise RuntimeError('Assertions must be enabled')
HERE = Path(__file__).resolve().parent
H35 = HERE.parent / 'H35'
sys.path.insert(0, str(H35))
from Check import transpose
import Eleven
from Dual import upper, verify
from Model import bound, system

TRIAL = HERE.parents[1] / 'inactive_recurrence/round5/Trial.json.gz'
PRICES = HERE / 'CollisionFree.json.gz'


def groups(expected):
    raw = TRIAL.read_bytes()
    assert sha256(raw).hexdigest() == 'c050c93ebddf293aa835feace6b611bd3d786d421836251e110fd98e13a1ae4b'
    parts = defaultdict(list)
    cells = set()
    for (e, c, D), _, mask in json.loads(gzip.decompress(raw)):
        if not mask:
            continue
        assert (e, c) in ((18, 0), (20, 0), (22, 0), (18, 5))
        m = int(c > 0)
        u = D-e-c
        assert u >= 0 and mask > 0
        for x in range(mask.bit_length()):
            if not (mask >> x & 1):
                continue
            assert (e, c, D, x) not in cells
            cells.add((e, c, D, x))
            # Only E <= e is needed. The synthetic E field is the upper
            # bound e, not a claim that all the induced edges are critical.
            t = (34, 33, e, D, e, 1, c, u, m, 0, m, 0, 0, 0, c, 0, 0, 0, x)
            w = bound(t)['W']
            cutoff = 1366 if e == 18 else 1368
            key = (e, c, 0 if c or e == 22 else max(w, cutoff))
            parts[key].append(t)
    assert len(cells) == 140 and len(parts) == 12
    if expected is not None:
        assert cells == expected
    return sorted(parts.items())


def make_model(group, B):
    _, _, _, _, e, _, c, _, m, *_ = group[0]
    U = max(bound(t)['W'] for t in group)
    V = max(bound(t)['WC'] for t in group)
    rows, rhs, labels, s = system(33, m, 22, U, V, B, H=34)
    rhs['rankcost'] = rhs['rank'] = 6
    rhs['strict'] = 25392 - 1524*(e+c)
    limit = {(18, 0): 2352, (20, 0): 6619}.get((e, c))
    if limit:
        rhs['slack'] = -limit
    for v, d in rows:
        d.pop('inc', None)
        d.pop('inc2', None)
        if v[0] == 'A':
            d['strict'] = -(0, 0, 513, 513, 1400, 2596)[v[2]-8]
            if limit:
                d['slack'] = d['strict'] - 52*d.get('rankcost', 0)
        if v[0] in ('A', 'M'):
            d['omit'] = (34-m)*d.get('rankcost', 0)
        if v[0] == 'C':
            d['omit'] = -6*(v[-1]-v[5])
        d['omit'] = d.get('omit', 0) + 15*sum(
            w for k, w in d.items() if isinstance(k, tuple) and k[0] == 'sh')
    eq = set(labels[:s])
    other = set(rhs).union(*(set(d) for _, d in rows)) - eq - {'width'}
    assert not {'inc', 'inc2'}.intersection(other | eq)
    return rows, rhs, sorted(eq, key=str) + sorted(other, key=str), s


def run(discover=False, expected=None):
    Eleven.check()
    if discover:
        sys.path.insert(0, str(H35))
        from Discover import price
        data = []
    else:
        data = json.loads(gzip.decompress(PRICES.read_bytes()))
    used = 0
    for key, group in groups(expected):
        B = 25 if key[1] else 27
        chain = [B]
        while B >= 0:
            model = make_model(group, B)
            n = len(model[2])
            if discover:
                sparse = [[j, y] for j, y in enumerate(price(model, group)) if y]
                data.append([list(key), B, sparse])
            k, start, sparse = data[used]
            used += 1
            assert tuple(k) == key and start == B
            assert sparse == sorted(sparse) and len(dict(sparse)) == len(sparse)
            p = [0]*n
            for j, y in sparse:
                assert type(j) is int and 0 <= j < n and type(y) is int
                p[j] = y
            cert = verify(model, p)
            assert cert == transpose(model, sparse)
            B = max(upper(cert, t) for t in group)
            assert B < start, (key, B, start)
            chain.append(B)
        print(key, 'cells', len(group), 'B caps', chain, flush=True)
    assert used == len(data)
    print('H34 post-Trial cells 140, residual 0, prices', used)
    if discover:
        PRICES.write_bytes(gzip.compress(json.dumps(data, separators=(',', ':')).encode(), mtime=0))


if __name__ == '__main__':
    assert sys.argv[1:] in ([], ['--discover'])
    run(bool(sys.argv[1:]))
