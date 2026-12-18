"""Reprice the simultaneous comparisons on all four initial threshold choices."""
import csv
import json
from collections import defaultdict
import Order24 as O
from Order24 import Triple as T, HERE, compute, V
import ZeroBoundary as Z

def gen(low=20, top=24, q=0, U=0, A=25, B=25):
    large = q >= 8
    M = T.model(low, top, A, B, q, 15 if large else 7, not large)
    old, M.cols = (M.cols, [])
    F, g = O.costs()
    M.rhs.update(weak=684, bonus=684)
    if U == 0:
        M.rhs['wt'] = M.target
        M.target = 1360 * 100
    groups = set()
    for v, z, c in old:
        if U == 0:
            c['wt'], z = (z, 0)
        if v[0] == 'vertex':
            _, d, b, t, k, f, r, a = v
            h = d - b
            p = (b, t, f, int(h == 0))
            if b - t - r > 34 - A - int(b < 6 and (not f)):
                continue
            if b == 13:
                if b - t > 4:
                    continue
                c['raw', p] = -198 - 2 * (0, 0, 1, 3, 3)[b - t]
            if b >= 6 and r + a == 1 and (top == 22):
                c['allHigh'] -= 4 * V.S.T[12][66 - d] - min((4 * V.S.T[12][66 - d - j] + 16 * j for j in (0, 1)))
            c['weak'] = -F[d + b]
            charge = 58 + min(58, g[d + b]) if b >= 6 and h in (2, 3) else 0
            c['bonus'] = -F[d + b] - charge
            if U == 0:
                z = 100 * (d + b)
            elif U > 0:
                c['slackH'] = 2 * (13 - d) * (t + h - a) * int(h > 0)
                if b >= 6:
                    groups.add(p)
                    floor = 4 * V.S.T[12][66 - d]
                    if r + a <= int(top == 24 and A <= 32 and (B >= 26)):
                        floor = min(floor, 18 + 4 * V.S.T[12][65 - d])
                    c['root', p] = U + min(2 * (h * h // 4), h * k) - floor
        if v[0] in ('mark', 'bare'):
            if v[0] == 'mark' and min(v[1][0], v[2][0]) >= 6:
                c['bonus'] = 126
            for p, y in (v[1:], v[1:][::-1]):
                if v[0] == 'bare' and p[0] == 13 and (y[0] < 6):
                    c['raw', p] -= (5 - y[0]) * (2 if p[1] == 9 else int(p[1] >= 11))
                if U > 0 and p[0] >= 6:
                    c['root', p] -= 2 * (y[0] + (y[0] if y[3] else 13))
        if v[0] == 'cut':
            _, a, e, D, L = v
            if D > 31 or a >= 2 * e:
                continue
            assert top == 24 or 2 * D - e < 2 * a
            c['rho'] = 2 * (e - max(16, 2 * (a // 4 + 1))) - 6
            c['AA'] = (24, 30, 34, 40, 46, 50, 56, 62, 68, 72, 78)[a - 24] - e
        if v[0] == 'unit' and v[1][2] and v[2][2]:
            c['rho'] = -1
        if v[0] == 'vertex' and v[5]:
            c['rho'] = v[7] * (v[1] - v[2] - 4)
            c['AA'] = -v[6]
        if top == 24:
            c.pop('weak', None)
            c.pop('bonus', None)
        M.add(v, z, c)
    if U > 0:
        V.B.LIMIT['mix'] = 67 * 13 * 13
        for p in sorted(groups):
            M.add(('mix', p), 0, {('root', p): 1, 'slackH': -1})
    if top == 24:
        del M.rhs['weak'], M.rhs['bonus']
    M.keys = sorted(set(M.rhs).union(*(set(c) for _, _, c in M.cols)), key=lambda x: (x not in M.eq, str(x)))
    M.eq.intersection_update(M.keys)
    M.start = len(M.cols)
    return M

def boost(q, U, lo, hi, A=26, B=34, seed=0):
    M = gen(lo, hi, q, U, A, B)
    bound = defaultdict(lambda: 100000)
    for l in csv.DictReader((HERE / 'Universal.csv').open()):
        key = tuple(map(int, (l['a'], l['e0'], l['D0'])))
        bound[key] = min(bound[key], int(l['score']))
    old, M.cols = (M.cols, [])
    if U > 0:
        M.rhs.update(ub=-U, wt=M.target)
        M.target = 136000
    for v, z, c in old:
        pay = 0
        if v[0] == 'vertex':
            _, d, b, t, k, f, r, a = v
            h = d - b
            if not f:
                c['eff'] = Z.score(Z.upper(b, h)) - 574 - 48 * (b >= 6)
            if U > 0:
                c['ub'] = -d - b
            c['slack1'] = 13 - d
            if not q and b >= 6:
                pay = 102 * max(T.U.Q[h - a] - seed, 0)
        if v[0] == 'cut':
            _, n, e, d, L = v
            if (n, e, d) not in bound:
                continue
            c['eff'] = -bound[n, e, d]
            if not q:
                pay = 102 * (n - 24) * seed
        if U > 0:
            c['wt'] = z - pay
            z = 100 * (v[1] + v[2]) if v[0] == 'vertex' else 0
        elif pay:
            c['wt'] -= pay
        M.add(v, z, c)
    M.rhs['slack1'] = 1
    M.keys = sorted(set(M.rhs).union(*(set(c) for _, _, c in M.cols)), key=lambda x: (x not in M.eq, str(x)))
    M.eq.intersection_update(M.keys)
    M.start = len(M.cols)
    return M

def weighted(M):
    M.target=M.rhs.pop('wt')
    M.cols=[(v,c.pop('wt',0),c) for v,z,c in M.cols]
    return M


def replay():
    prices=json.loads((HERE/'Restart.json').read_text())
    with (HERE.parent/'Open33.csv').open() as file:
        opened={tuple(int(row[k]) for k in ('a','e','D')) for row in csv.DictReader(file)}
    base={k for k in opened if k[1]==24 and k[0]>=26}
    assert len(base)==56 and all(26<=a<=32 and 0<=d-e<=7 for a,e,d in base)
    def check(name,M,keys=base,limit=0):
        residual=compute(M,prices[name])
        result=max(residual[k] for k in keys)
        print(name,len(keys),result,flush=True)
        assert result<limit
    check('Width',gen(24,24,0,0,26,34),limit=200*10**8)
    for seed in (2,3,5):
        check('Threshold'+str(seed),weighted(boost(0,1360,24,24,26,34,seed)))
    check('Width0',boost(0,1360,24,24,26,34,0))
    for a,b in ((26,29),(30,32)):
        keys={k for k in base if a<=k[0]<=b}
        check('Roots'+str(a),weighted(boost(0,1358,24,24,a,b,0)),keys)
    keys={k for k in opened if k[0]>=26 and 20<=k[1]<=22 and k[2]-k[1]>=8}
    check('Large',gen(16,22,8,-1,26,34),keys)


if __name__=='__main__':
    replay()
