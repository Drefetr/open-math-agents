"""Conditional H=32 repricing with original witness order and rank bounds."""
from hashlib import sha256
from pathlib import Path
import tempfile

from Focus31 import keys
from Focus31Tail import BOOST, HERE, ROOT, S, V, read, table, write


def drop(n):
    return (0, 8, 14, 18, 22)[min(n, 4)]


def model(lo, hi, used, old=False, bottom=27, top=35):
    assert 18 <= lo <= hi <= 46 and 27 <= bottom <= top <= 35
    V.CASES = {**V.CASES, 32: []}
    save = V.AllHigh.apply
    V.AllHigh.apply = lambda m, hi: m
    try:
        m = V.system(32, lo, hi, bottom, top)
    finally:
        V.AllHigh.apply = save
    assert m.target == 87*1336
    t = BOOST[12]
    tag = 'old40-46' if old else f'{lo}-{hi}/{bottom}-{top}'
    for j in range(1, 2+(hi-18)//8):
        for n in range(53-j, 67-j):
            used.add((12, n, t[n], 'LiveDeletion.cpp', tag, 'conditional', j))
    for v, _, c in m.cols:
        if v[0] == 'vertex':
            _, d, b, y, k, f, r, a = v
            h = d-b
            width = (32-2*y)*(d+b)+2*(13-d)*(h-a)
            avg = 6*width+(32-y)*(5-b)*f+y*r
            if b >= 6:
                e = hi-drop(r+a)
                link = min(2*(h*h//4), h*k)
                j = 0 if e < 18 else 1 if e <= 38 else 2
                if old:
                    j = 0 if e < 14 else 1 if e <= 34 else 2
                for i in range(j+1):
                    n = 66-d-i
                    used.add((12, n, t[n], 'allHigh', tag, 'conditional', ''))
                width += link-min(4*t[66-d-i]+16*i for i in range(j+1))
                if not old:
                    limit = 0 if e < 18 else 1 if e < 26 else 2
                    args = [66-d-i for i in range(limit+1)]
                    for n in args:
                        used.add((12, n, t[n], 'average', tag, 'conditional', ''))
                    avg += 6*link-min(24*t[n]+96*i+128*(i > 0) for i, n in enumerate(args))
            c['allHigh'] = width
            if old:
                continue
            c['average'] = avg
            p = b, y, f, int(d == b)
            g = h-a if f else a
            c['cent'] = int(g >= 2)*g-f*g
            if f:
                c['recv', p] = -20-g
                c['rece', p] = -20
        elif v[0] == 'mark':
            _, x, y = v
            c['allHigh'] = sum(-2*(13+q[0]) for p, q in ((x, y), (y, x)) if p[0] >= 6)
            if old:
                continue
            c['average'] = sum(-12*(13+q[0])+q[0]-q[1]-(5-q[0])*q[2]
                               for p, q in ((x, y), (y, x)) if p[0] >= 6)
            for p, q in ((x, y), (y, x)):
                if p[2]:
                    c['recv', p] += 12-q[0]
                    if q[2]:
                        c['rece', p] += 12-q[0]
        elif v[0] == 'unit' and not old:
            _, p, q = v
            if p[2]:
                c['recv', p] = -1
                if q[2]:
                    c['rece', p] = -1
    return keys(m)


def main():
    for name in ['Early.sha256', 'EarlyReplacement.sha256']:
        for line in (HERE/name).read_text().splitlines():
            digest, path = line.split('  ')
            if path.endswith(('.py', '.cpp')):
                assert sha256((ROOT/path).read_bytes()).hexdigest() == digest
    assert all(8*c-2*(c*c//3) >= drop(c) for c in range(9))
    assert all(drop(i)+drop(j) >= drop(i+j) for i in range(9) for j in range(9))
    assert 8*27-4*38 > 2*27 and 38-drop(4) < 18 and 46-drop(1) <= 38
    old = read(ROOT/'order67_lower33'/'UpperPrices.json',
               'bb8a31a75cc90fa3890628f21209facef5f847221c93eaa7a44008e37260af55')
    with tempfile.TemporaryDirectory() as folder:
        rows = table(Path(folder))
    V.deletion_table = lambda: rows
    S.T = BOOST
    used, covered = set(), set()
    print('Historical last', end=' ', flush=True)
    assert model(40, 46, used, old=True).verify(old['last'], False) == 181013810285

    prices = read(HERE/'Focus32Mid.json.gz',
                  '086a42bf9bd4400cdf745032825650995ef964575937d288595570706162dc71')
    for name, p in prices.items():
        lo, hi = map(int, name.split('-'))
        m = model(lo, hi, used)
        print(name, end=' ', flush=True)
        assert m.verify(p) < 0
        covered.update(v[1:4] for v, _, _ in m.cols if v[0] == 'cut')
        del m
    assert covered == {(n, e, d) for n in range(27, 36)
                       for e in range(28, 47, 2) for d in range(e, 5*n+1)}
    print(len(covered), 'distinct (T,e,D) triples')
    write('Focus32MidInputs.csv', 'cap order bound source consumer status j', sorted(used))


if __name__ == '__main__':
    main()
