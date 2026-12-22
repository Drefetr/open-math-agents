"""Rebuild the original 34-high price screen. See Original34.md."""
from collections import Counter
import csv
import io
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'simultaneous_selection' / 'upper'))
import Upper33
import Upper40
from Residual import compute


def bounds():
    caps = {}
    with (ROOT / 'inactive_recurrence' / 'coverage.csv').open() as f:
        for row in csv.DictReader(f):
            a, c, R, t, s, g = (int(row[x]) for x in ('a', 'c', 'R', 't', 's', 'g'))
            assert t > 0 and min(s, g) >= 0
            cap = 2 * ((a*c + (67-a)*R) // (2*t))
            caps[a] = min(caps.get(a, 1000), cap)
    assert [caps[a] for a in range(25, 34)] == [30,34,40,46,50,56,62,68,72]
    return caps


def base_model(caps):
    M = Upper33.columns(Upper33.U.table, 16, 72, 34)
    assert (M.rhs['H'], M.rhs['L']) == (34, 33)
    Upper40.clip(M)
    M.rhs['weighted'] = M.target
    M.target = 0
    old, M.cols = M.cols, []
    for v, z, c in old:
        if v[0] == 'vertex':
            _, d, b, t, k, f, r, j = v
            if b == 13:
                if b-t > 4:
                    continue
                c['raw', (13,t,0,1)] = -198 - 2*(0,0,1,3,3)[b-t]
            if f:
                c['aa'] = -r
        if v[0] == 'bare':
            for p, y in (v[1:], v[1:][::-1]):
                if p[0] == 13 and y[0] < 6:
                    c['raw',p] -= (5-y[0]) * (2 if p[1] == 9 else int(p[1] >= 11))
        if v[0] == 'cut':
            _, a, e, d, _ = v
            if a < 25 or a >= 2*e or e > caps[a]:
                continue
            c['aa'] = caps[a] - e
        c['weighted'] = z
        # At a fixed cut the objective is constant. Test it after pricing.
        M.cols.append((v, 0, c))
    return M


def roots(M, cap):
    assert cap in (52, 46)
    Upper40.high(M, cap)
    if cap == 46:
        return
    T = Upper33.V.S.T[12]
    for v, _, c in M.cols:
        if v[0] == 'vertex' and v[2] >= 6:
            _, d, _, _, _, _, r, j = v
            rem = cap - (0,8,14,18,22)[min(r+j,4)]
            if rem > 46:
                floor = min(4*T[66-d-i] + 16*i for i in range(3))
                c['allHigh'] += max(0, floor - (4*T[63-d] + 48))


def table():
    assert __debug__
    caps = bounds()
    M = base_model(caps)
    domain = {(a,e,d) for a in range(25,34) for e in range(16,caps[a]+1,2)
              if a < 2*e for d in range(e,5*a+1)}
    assert len(domain) == 18761
    book = json.loads((HERE / 'Original34.json').read_text())
    status = {}
    labels = []
    for name, cap in [('host',72), ('next',52), ('final',46)]:
        if cap < 72:
            assert max(e for a,e,d in domain - status.keys()) <= cap
            roots(M, cap)
        M.keys = sorted(set(M.rhs).union(*(set(c) for _, _, c in M.cols)), key=str)
        assert len(M.keys) == len(set(map(str, M.keys)))
        for objective in ('e', 'd'):
            tag = name + objective
            labels.append(tag)
            scores = compute(M, book[tag])
            assert scores.keys() == domain
            for key in domain - status.keys():
                if scores[key] < 0:
                    status[key] = tag
        left = domain - status.keys()
        stats = (len(left), max(e for a,e,d in left), max(d for a,e,d in left))
        assert stats == {'host':(2872,52,55), 'next':(1929,46,49), 'final':(1880,44,47)}[name]
        print(name, *stats, flush=True)
    assert set(labels) == set(book)
    print(Counter(status.values()))
    out = io.StringIO()
    w = csv.writer(out, lineterminator='\n')
    w.writerow(['H0','a','e0','inputD0',*labels,'retainedD0'])
    for a,e in sorted({(a,e) for a,e,d in domain}):
        masks = Counter()
        for d in range(e,5*a+1):
            masks[status.get((a,e,d), 'retainedD0')] |= 1 << d
        initial = sum(1 << d for d in range(e,5*a+1))
        assert sum(masks.values()) == initial
        w.writerow([34,a,e,hex(initial),*(hex(masks[x]) for x in labels+['retainedD0'])])
    return out.getvalue()


if __name__ == '__main__':
    result = table()
    path = HERE / 'Original34.csv'
    if '--write' in sys.argv:
        path.write_text(result)
    assert result == path.read_text()
