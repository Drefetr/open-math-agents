"""Conditional cap-thirteen comparison tests at 31 original highs and 18 <= e <= 24."""
from hashlib import sha256
import gzip
import json
from Early import F, HERE, ROOT, floors, terminals, write
from EarlyReplacement import V, S, THETA

Q = (0, 0, 0, 0, 2, 2, 3, 5)
ORDINARY = floors('000')
BOOST = F.propagate({(11, 47): 168, (11, 48): 180, (11, 49): 192, (12, 51): 178})
USED = set()


def keys(m):
    allkeys = set(m.rhs)
    for _, _, c in m.cols:
        allkeys.update(c)
    assert m.eq <= allkeys
    m.keys = sorted(allkeys, key=lambda x: (x not in m.eq, str(x)))
    m.start = len(m.cols)
    return m


def build(bot, top, low, high, kind, tables, e):
    assert 27 <= bot <= top <= 36
    assert e in (18, 20, 22, 24) and e <= low <= high
    tag = f'{e}/{kind}/{bot}-{top}/{low}-{high}'
    t = tables[12]
    terminal = terminals(tables, 4)[0]
    for n in range(52, 66):
        USED.add((12, n, t[n], 'weighted or degree penalty', tag, 'conditional'))
    rows = []
    for size in range(bot, top+1):
        for debt in range(low, min(high, 5*size)+1):
            cost = 534+min(102*(debt//size), (102*debt-58*e)//size)
            rows.append((size, e, debt, terminal+cost))
    V.deletion_table = lambda: rows
    S.T = tables
    # Because every witness spans, the penalty uses at most one
    # additional deletion and none after removal of any active vertex.
    # These limits agree with AllHigh.py at its 18 setting for u=0,1,2,3.
    assert [max(0, 1+(18-g-14)//8) for g in [0, 8, 14, 16]] == [1, 0, 0, 0]
    save = V.AllHigh.apply
    V.AllHigh.apply = lambda m, hi: save(m, 18)
    try:
        m = V.system(31, e, e, bot, top)
    finally:
        V.AllHigh.apply = save
    assert m.target == 87*1336
    old, m.cols = m.cols, []
    cuts = set()
    for v, s, c in old:
        if v[0] == 'vertex':
            _, d, b, y, k, f, r, a = v
            p = b, y, f, int(d == b)
            j = d-b-a
            g = j if f else a
            if f:
                c['recv', p] = -20-g
                c['rece', p] = -20
            if b >= 6:
                for n in range(66-d-int(r+a == 0), 67-d):
                    USED.add((12, n, t[n], 'AllHigh.py', tag, 'conditional'))
            if high <= 23:
                z = 36-bot-(b-y-r)-int(not f and b < 6)
                if z < 0 or g > high-e or f and 13-d+g > high-e:
                    continue
                if high <= 19 and g:
                    continue
                if not f and j:
                    c['hinc', p] = -max(0, j-z)
            c['cent'] = (g >= 2)*g-f*g
        elif v[0] == 'mark':
            _, x, y = v
            for p, q in ((x, y), (y, x)):
                if p[2]:
                    c['recv', p] += 12-q[0]
                    if q[2]:
                        c['rece', p] += 12-q[0]
                if high <= 23 and not p[2] and q[0] >= 6:
                    c['hinc', p] += 1
        elif v[0] == 'unit':
            _, p, q = v
            if p[2]:
                c['recv', p] = -1
                if q[2]:
                    c['rece', p] = -1
        elif v[0] == 'cut':
            cuts.add(v[1:])
            assert s == 3*v[4]
        m.add(v, s, c)
    assert len(cuts) == len(rows) and set(rows) == cuts
    if kind == 'plain':
        return keys(m)
    if kind == 'donor':
        assert high < bot
        f = [2*(i*i+t[65-i])-66*i for i in range(14)]
        paired = [min(f[i]+f[w-i] for i in range(max(0, w-13), min(w, 13)+1))
                  for w in range(27)]
        drops = [0]+[paired[w-1]-paired[w] for w in range(1, 27)]
        assert min(drops[1:]) == 38 and drops[1:] == sorted(drops[1:], reverse=True)
        g = drops[18]
        assert 2*g+(g-38+1)//2 <= 126
        U = top-4
        m.rhs['donor'] = U*(8*g+5*76-paired[18])
        for v, _, c in m.cols:
            if v[0] == 'vertex':
                _, d, b, y, k, f, r, a = v
                charge = g+min(g, drops[d+b]) if b >= 6 and d-b in (2, 3) else 0
                c['donor'] = -U*(paired[d+b]+charge)
            elif v[0] == 'mark' and min(v[1][0], v[2][0]) >= 6:
                c['donor'] = 126*U
            elif v[0] == 'bare':
                for p, q in (v[1:], v[1:][::-1]):
                    if p[0] == 5 and p[2]:
                        bound = q[0]+(q[0] if q[3] else 13)
                        c['donor'] -= paired[bound-2]-paired[bound]-76
        return keys(m)
    assert kind in ('parity', 'slack', 'select') and high <= 23 and terminal == 276
    if kind == 'parity':
        assert e == 18
    if kind == 'select':
        assert e == 20 and high-e <= 4
    slack = kind == 'slack'
    theta = [0]*10+[6, 18, 32, 46] if slack else THETA
    slopes = [y-x for x, y in zip(theta, theta[1:])]
    assert slopes == sorted(slopes) and slopes[0] == 0 and slopes[-1] == 14
    if slack:
        assert high <= 19 and bot >= 32
        assert 58*13+2*(13*13+t[52])-66*13-theta[13] == 566
        assert min(t[66-i]-t[65-i] for i in range(14)) == 11
        assert all(14*(11-5-(9-i)//2) >= 10*i for i in range(1, 9))
        USED.add((12, 66, t[66], 'degree difference', tag, 'conditional'))
    N, U = bot-high, top-4
    assert 1 <= N <= U <= 32
    scale = 14*N*U if slack else 1
    assert min(2*(i*i+t[65-i])-8*i-theta[i] for i in range(14)) == 560
    assert 29*1336-(66*560+29*36-70) == 810
    m.rhs['previousScore'] = m.target
    m.target = scale*m.target+(30*N*U*32 if slack else 0)
    old, m.cols = m.cols, []
    for v, s, c in old:
        c['previousScore'] = s
        score = gain = 0
        if v[0] == 'vertex':
            _, d, b, y, k, f, r, a = v
            j = d-b-a
            score = 87*(d+b)-29*j*(1-f)
            member = int(f and b == 5)
            if slack:
                gain += 14*N*42*member*(5-y)
                if b == 13:
                    gain += 18*14*U*max(0, N-r)
                if not f and r and not a:
                    fee = min(4*(t[66-i]-t[65-i])-36 for i in range(b, d+1))
                    gain += 21*U*fee*max(0, N-r)
                if not f and (a or not r):
                    gain -= 21*N*16*b
                gain -= 21*N*(b-r)*max(0, 4*r+2*a-16)
                if f:
                    gain -= 60*N*(b-y-r)*a
            else:
                score -= member*(5-y)
            if b >= 6:
                assert not f and 0 <= j <= 7
                z = 36-bot-(b-y-r)
                u, rem = divmod(j+Q[j], 3)
                phi = (3-rem)*theta[b+u]+(rem*theta[b+u+1] if rem else 0)
                def upper(i, l):
                    if i == l and 36-bot <= 6:
                        return 0
                    if i == l == 7:
                        return 4
                    return Q[i]
                saved = min(102*sum(Q[j]-upper(i, l) for i in range(l, j+1))//(j-l+1)
                            for l in range(min(z, j)+1))
                score += 116*Q[j]-phi-saved
        elif v[0] in ('mark', 'bare'):
            marked = v[0] == 'mark'
            score = 14*int(marked and min(v[1][0], v[2][0]) >= 6)
            if slack:
                for p, q in (v[1:], v[1:][::-1]):
                    if p[0] == 5 and p[2]:
                        gain += 21*N*q[1]*(2 if marked else 4)
                        if marked and q[2]:
                            gain += 60*N*(q[0]-q[1])
        elif v[0] == 'cut':
            assert v[4] == 810
            score = 3*810-174*(not slack and e == 18 and v[3] < 23)
        m.add(v, score*scale-gain, c)
    return keys(m)


def main():
    for name in ['Early.sha256', 'EarlyReplacement.sha256']:
        for line in (HERE/name).read_text().splitlines():
            digest, path = line.split('  ')
            if path.endswith(('.py', '.cpp')):
                assert sha256((ROOT/path).read_bytes()).hexdigest() == digest
    raw = (HERE/'Focus31.json.gz').read_bytes()
    assert sha256(raw).hexdigest() == 'fe40b4a4a94bb74ca391d62b5be84b43a7cffc285947b02a9bf3ecec9da74104'
    prices = json.loads(gzip.decompress(raw))
    covered = set()
    for name, p in prices.items():
        e, kind, *ranges = name.split(':')
        e = int(e)
        b, t, lo, hi = map(int, ranges)
        m = build(b, t, lo, hi, kind, ORDINARY if kind == 'plain' else BOOST, e)
        print(name, end=' ', flush=True)
        assert m.verify(p) < 0
        for v, _, _ in m.cols:
            if v[0] == 'cut':
                assert v[2] == e
                covered.add((e, v[1], v[3]))
        del m
    assert {(e, n, d) for e in (18, 20, 22, 24) for n in range(27, 37)
            if e > 18 or n in (27, 28, 32, 33, 34, 35)
            for d in range(e, 5*n+1)} <= covered
    print(len(covered), 'distinct (e,T,D) triples')
    write('Focus31Inputs.csv', 'cap order bound source consumer status', sorted(USED))


if __name__ == '__main__':
    main()
