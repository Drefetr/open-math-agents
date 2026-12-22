"""Conditional alternative at original H=28,29. No optimizer is invoked."""
from collections import defaultdict
from hashlib import sha256
import gzip
import json
import sys
import tempfile
from pathlib import Path
from Early import B, S, HERE, ROOT, LOW, generate, floors, terminals, check, write

A = ROOT/'order67_lower33'/'Order67Lower32'/'Order67Excess16'/'Order67Lower30'
sys.path.insert(0, str(A))
import Verify as V

assert V.ROOT == A and V.B is B and V.S is S
BASE = floors('000')
THETA = [0]*10+[6, 16, 30, 44]
ARCHIVE = HERE/'EarlyReplacement.json.gz'
USED = defaultdict(set)


def start(h, lo, hi, tab):
    # S.system expects the vertex score before applying its theta adjustment.
    # At H=28 the underlying class has already applied it, so undo it once.
    class Unweighted(B.System):
        def __init__(self, *args):
            super().__init__(*args)
            for i, (v, s, c) in enumerate(self.cols[:self.start]):
                if v[0] != 'vertex':
                    continue
                _, d, b, _, k, _ = v
                u = d-b
                raw = 39*(d+b-(max(u-3, 0) if k+1 == u else 0))-26*(u == 2)
                assert s == (29*(raw//13)-3*THETA[b] if h == 28 else raw)
                self.cols[i] = v, raw, c

    S.H, S.L, S.T = h, 67-h, BASE
    old = B.System, B.losses, S.table
    B.System = Unweighted
    B.losses = S.table = lambda mode: tab
    try:
        return S.system(lo, hi, 24, 67-h)
    finally:
        B.System, B.losses, S.table = old


def model(h, lo, hi, tab, allhigh):
    assert h in (28, 29) and 14 <= lo <= hi <= 102
    m = start(h, lo, hi, tab)
    assert m.H == h and m.target == 87*1336
    columns, m.cols = m.cols, []
    cuts = set()
    for v, score, c in columns:
        if v[0] == 'vertex':
            _, d, b, t, k, f, r, a = v
            u = d-b
            p = b, t, f, int(u == 0)
            expected = 87*(d+b-(max(u-3, 0) if k+1 == u else 0))-58*(u == 2)-3*THETA[b]
            assert score == expected
            vals = V.supply(u, k, a, f)
            if not vals:
                continue
            if u:
                c['unit', p] = min(c['unit', p], vals[0])
                c['toA', p] = vals[1]
                c['other', p] = vals[2]
                for i in range(1, 12):
                    c['tail', p, i] = min(c['tail', p, i], vals[2+i])
            if f:
                c['dense'] = 10*(a >= 9)-2
            if allhigh:
                total = (h-2*t)*(d+b)+2*(13-d)*(u-a)
                if b >= 6:
                    drop = (0, 8, 14, 16)[min(r+a, 3)]
                    limit = max(0, 1+(hi-drop-14)//8)
                    choices = [66-d-z for z in range(limit+1)]
                    USED[h, lo, hi].update(choices)
                    lower = min(4*BASE[12][n]+16*z for z, n in enumerate(choices))
                    total += min(2*(u*u//4), u*k)-lower
                c['allHigh'] = total
        elif v[0] == 'unit':
            _, recipient, donor = v
            c['toA' if recipient[2] else 'other', donor] = -1
        elif v[0] == 'mark' and allhigh:
            _, x, y = v
            c['allHigh'] = -2*sum(13+q[0] for p, q in ((x, y), (y, x)) if p[0] >= 6)
        elif v[0] == 'cut':
            _, t, e, debt, loss = v
            assert 24 <= t <= 67-h and e % 2 == 0 and 2*e > t and e >= 14
            assert score == 3*loss
            cuts.add((t, e, debt))
        m.add(v, score, c)
    # Covers the entire numerical domain, without a realizability claim.
    assert cuts == {(t, e, d) for t in range(24, 68-h) for e in range(lo, hi+1, 2)
                    if 2*e > t for d in range(e, 5*t+1)}
    keys = set(m.rhs)
    for _, _, c in m.cols:
        keys.update(c)
    m.keys = sorted(keys, key=lambda x: (x not in m.eq, str(x)))
    assert m.eq <= keys
    m.start = next(i for i, (v, _, _) in enumerate(m.cols) if v[0] == 'cut')
    return m


def inputs():
    for j in range(1, 13):
        for i in range(14):
            n = 66-j-i
            yield 12, n, BASE[12][n], 'LiveDeletion.cpp/000', 'weighted', 'conditional', j
    for (h, lo, hi), used in sorted(USED.items()):
        for n in sorted(used):
            yield 12, n, BASE[12][n], 'EarlyReplacement.py', f'allHigh/{h}/{lo}-{hi}', 'conditional', ''


def main():
    for line in (HERE/'Early.sha256').read_text().splitlines():
        digest, path = line.split('  ')
        assert sha256((ROOT/path).read_bytes()).hexdigest() == digest
    paths = [A/name for name in ('MaxLink.cpp', 'MaxLink.py', 'Verify.py', 'AllHigh.py',
                                  'All31Simple.py', 'All31Light.py', 'TenPrice.py')] + [ARCHIVE]
    check(HERE/'EarlyReplacement.sha256',
          ''.join(f'{sha256(p.read_bytes()).hexdigest()}  {p.relative_to(ROOT)}\n' for p in paths))
    with tempfile.TemporaryDirectory() as td:
        tab = generate(Path(td), BASE, 4, transfer=True)
    assert len(tab) > 0 and len(terminals(BASE, 4)) == 12
    prices = json.loads(gzip.decompress(ARCHIVE.read_bytes()))
    # Retain the original excess tests, independent of the comparison floors.
    for h in (28, 29):
        q = json.loads((LOW/'prices'/f'{h}_excess.json').read_text())
        assert B.System(h, 'excess').verify(q) < 0
    covered = set()
    for code, p in sorted(prices.items()):
        h, lo, hi = map(int, code.split('-'))
        assert lo % 2 == hi % 2 == 0
        part = {(h, e) for e in range(lo, hi+1, 2)}
        assert covered.isdisjoint(part)
        covered |= part
        m = model(h, lo, hi, tab, p.get('allHigh', 0) != 0)
        print(code, end=' ')
        assert m.verify(p) < 0
        del m
    assert covered == {(h, e) for h in (28, 29) for e in range(14, 103, 2)}
    write('EarlyReplacementInputs.csv', 'cap order bound source consumer status j', inputs())


if __name__ == '__main__':
    main()
