"""Completion at H=33, without transferring any reduced-only cut backwards."""
import json
import csv
import Layer as L
from Layer import HERE, V, compute

def last(a, q, U=0):
    M = L.joint(q, U, a, a, 18, 22)
    old, M.cols = (M.cols, [])
    M.rhs['X'] = 85 if a == 34 else 88
    if a == 33:
        M.rhs['cross'] = 5
    M.rhs['mixed'] = -2
    for v, z, c in old:
        if v[0] == 'vertex':
            _, d, b, t, k, f, r, j, s = v
            h = d - b
            if d < 6 or (h and (h < 5 or k > h - 3)):
                continue
            if not f and h - j > 1:
                continue
            if not f and b < 6 and (not h):
                continue
            c['X'] = max(0, b - 9)
            c['cross'] = f * (h - j)
            c['mixed'] = -int(h > 0 and (not f))
        if v[0] == 'cut':
            if v[3] - v[2] > 11 or (a == 34 and v[2] > 20):
                continue
        M.add(v, z, c)
    M.keys = sorted(set(M.rhs).union(*(set(c) for _, _, c in M.cols)), key=lambda x: (x not in M.eq, str(x)))
    M.eq.intersection_update(M.keys)
    return M

def tighten(U, a=34, lo=18, hi=20, q=0):
    M = L.roots(q, U, a, a, lo, hi)
    old, M.cols = (M.cols, [])
    M.rhs['X'] = 85
    M.rhs['mixed'] = -2
    for v, z, c in old:
        if v[0] == 'vertex':
            _, d, b, t, k, f, r, j, s = v
            h = d - b
            if d < 6 or (h and (h < 5 or k > h - 3)):
                continue
            if not f and h - j > 1:
                continue
            if not f and b < 6 and (not h):
                continue
            c['X'] = max(0, b - 9)
            c['mixed'] = -int(h > 0 and (not f))
            if f:
                c['heavy'] = -(0, 0, 513, 513, 1400, 2596)[j - 8]
        if v[0] == 'cut':
            c['heavy'] = 1524 * v[2] - 760 * a - 312
        M.add(v, z, c)
    M.keys = sorted(set(M.rhs).union(*(set(c) for _, _, c in M.cols)), key=lambda x: (x not in M.eq, str(x)))
    M.eq.intersection_update(M.keys)
    return M

def stronger(U, e, score):
    M = tighten(U, lo=e, hi=e)
    old, M.cols = (M.cols, [])
    M.rhs['wt'] = M.target
    M.target = 136000
    for v, z, c in old:
        c['wt'] = z
        if v[0] == 'vertex':
            _, d, b, t, k, f, r, j, s = v
            h = d - b
            c['bound'] = -int(h and (not f))
            c['c0'] = int(f) * (h - j)
        M.add(v, 100 * (v[1] + v[2]) if v[0] == 'vertex' else 0, c)
    M.rhs['bound'] = 0 if score == 0 else -1
    M.eq.add('c0')
    M.rhs['c0'] = score
    M.keys = sorted(set(M.rhs).union(*(set(c) for _, _, c in M.cols)), key=lambda x: (x not in M.eq, str(x)))
    return M

def exact(U, m, cap=False):
    M = stronger(U, 18, m)
    old, M.cols = (M.cols, [])
    for v, z, c in old:
        if v[0] == 'vertex':
            _, d, b, t, k, f, r, j, s = v
            h = d - b
            if not f and (j != h or (h and h != m)):
                continue
            if f and j >= 12:
                continue
            if f and m == 0 and (h != j):
                continue
            if f and h - j > 1:
                continue
            if not f and b >= 10 and (b - t > {10: 7, 11: 6, 12: 5, 13: 4}[b]):
                continue
            if f and j >= 10:
                c['heavycount'] = -1
            if f and j == 11:
                c['elev'] = -1
        if v[0] == 'cut':
            if v[3] < 18 + m:
                continue
            c['heavycount'] = 2
            c['elev'] = 2
        if cap:
            z = c.pop('wt', 0)
        M.add(v, z, c)
    if cap:
        M.target = M.rhs.pop('wt')
    M.keys = sorted(set(M.rhs).union(*(set(c) for _, _, c in M.cols)), key=lambda x: (x not in M.eq, str(x)))
    M.eq.intersection_update(M.keys)
    return M


def replay():
    prices=json.loads((HERE/'Complete.json').read_text())
    cap={}
    with (HERE/'Layer.csv').open() as file:
        for row in csv.DictReader(file):
            a,e,d=map(int,(row['a'],row['e'],row['D']))
            if a==34 and d-e<=7:cap[e,d]=int(row['W_cap'])
    def check(M,name):
        results=compute(M,prices[name])
        print(name,len(results),max(results.values()),flush=True)
        return results
    assert max(check(last(33,0),'h33_0').values())<0
    assert max(check(tighten(1362,lo=20,hi=20),'pc20').values())<0
    assert max(cap[20,d] for d in range(25,28))<=1362
    def narrow(e,U):
        r=check(stronger(U,e,0),f'wc{e}_{U}')
        for d in range(e,e+8):
            if cap[e,d]<=U:
                w=1360+r[34,e,d]//(100*10**8)
                cap[e,d]=min(cap[e,d],w-(w-e)%4)
    assert max(cap[20,d] for d in range(20,28))<=1370
    for U in (1370,1368,1366,1364):
        narrow(20,U)
    assert max(cap[20,d] for d in range(20,28))<=1362
    for m,U in ((5,1368),(6,1366),(7,1364)):
        assert max(cap[18,d] for d in range(18+m,26))<=U
        assert max(check(exact(U,m,True),f'v{m}_{U}').values())<0
    assert max(cap[18,d] for d in range(18,26))<=1374
    narrow(18,1374)
    assert max(check(tighten(1360),'p1360').values())<0
    print('Caps for D=18..25',*[cap[18,d] for d in range(18,26)])


if __name__=='__main__':
    replay()
