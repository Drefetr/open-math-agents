"""Low internal excess, original H=32. Exact conditional price replay."""
from hashlib import sha256
from pathlib import Path
import tempfile
from Early import ROOT, HERE, terminals, write
from Focus31 import keys, Q
from Focus31Tail import BOOST, V, S, read, table
from Focus32Mid import model


def build(e, bot, top, low, high, kind, tab, used):
    assert e in (18, 20, 22, 24, 26) and kind in (0, 1) and e <= low <= high
    V.deletion_table = lambda: [row for row in tab if low <= row[2] <= high]
    S.T = BOOST
    m = model(e, e, used, False, bot, top)
    if kind == 0:
        return m
    assert high <= e+7 and top <= 35
    theta = [0]*10+[6, 18, 32, 46]
    assert min(2*(i*i+BOOST[12][65-i])-8*i-theta[i] for i in range(14)) == 560
    slopes = [y-x for x, y in zip(theta, theta[1:])]
    assert slopes == sorted(slopes) and slopes[-1] == 14
    first, second = terminals(BOOST, 4)[:2]
    assert first == 276 and 29*1336-(66*560+29*36-70) == 534+first
    m.rhs['previousScore'] = m.target
    old, m.cols = m.cols, []
    for v, s, c in old:
        c['previousScore'] = s
        score = 0
        if v[0] == 'vertex':
            _, d, b, y, k, f, r, a = v
            p = b, y, f, int(b == d)
            j = d-b-a
            g = j if f else a
            z = 35-bot-(b-y-r)-int(not f and b < 6)
            if z < 0 or g > high-e or f and g+13-d > high-e:
                continue
            if high <= e+1 and g:
                continue
            if not f and j:
                c['hinc', p] = -max(0, j-z)
            score = 87*(d+b)-29*j*(1-f)
            if b >= 6:
                assert not f and 0 <= j <= 7
                u, rem = divmod(j+Q[j], 3)
                phi = (3-rem)*theta[b+u]+(rem*theta[b+u+1] if rem else 0)
                def upper(i, l):
                    if i == l and 35-bot <= 6:
                        return 0
                    if i == l == 7:
                        return 4
                    return Q[i]
                saved = min(102*sum(Q[j]-upper(i, l) for i in range(l, j+1))//(j-l+1)
                            for l in range(min(z, j)+1))
                score += 116*Q[j]-phi-saved
        elif v[0] == 'mark':
            x, y = v[1:]
            for p, q in ((x, y), (y, x)):
                if not p[2] and q[0] >= 6:
                    c['hinc', p] += 1
            score = 14*int(min(x[0], y[0]) >= 6)
        elif v[0] == 'cut':
            assert v[4] < 2*534+second
            score = 3*v[4]+174*(v[3] >= e+5)
        m.add(v, score, c)
    return keys(m)


def main():
    for name in ['Early.sha256', 'EarlyReplacement.sha256']:
        for line in (HERE/name).read_text().splitlines():
            digest, path = line.split('  ')
            if path.endswith(('.py', '.cpp')):
                assert sha256((ROOT/path).read_bytes()).hexdigest() == digest
    with tempfile.TemporaryDirectory() as folder:
        rows = table(Path(folder))
    used, covered = set(), set()
    prices = read(HERE/'Focus32Low.json.gz',
                  '192ed5453f0b90528f07420fb2377af30057b5349f6e293ce9bc3d0957597700')
    for name, p in prices.items():
        m = build(*map(int, name.split('-')), rows, used)
        print(name, end=' ', flush=True)
        assert m.verify(p) < 0
        covered.update(v[1:4] for v, _, _ in m.cols if v[0] == 'cut')
        del m
    assert covered == {(n, e, d) for n in range(27, 36)
                       for e, lo in [(18,34), (20,33), (22,32), (24,24 if n <= 28 else 32), (26,26)]
                       for d in range(lo, 5*n+1)}
    print(len(covered), 'distinct (T,e,D) triples')
    write('Focus32LowInputs.csv', 'cap order bound source consumer status j', sorted(used))


if __name__ == '__main__':
    main()
