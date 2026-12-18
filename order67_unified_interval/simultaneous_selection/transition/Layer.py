"""Layered incidence prices after Restart. All verification uses integers."""
from functools import lru_cache
import csv
import json
import sys
import io
from Restart import O, T, V, HERE, boost, compute
TT = O.T
F, g = O.costs()

@lru_cache(None)
def cst(A, f, b, h, p, j):
    w = 2 * b + h

    def value(l):
        r = w - l
        t = min(l - b, h - j)
        return (b - p) * w + t * l + (h - j - t) * r + (1 - f) * (TT[65 - l] + TT[65 - r])
    return (67 - A) * w - 2 * min((value(l) for l in range(b, w // 2 + 1)))

@lru_cache(None)
def pay(A, f, b, h, p, j, e=16):
    w = 2 * b + h
    costs = 0
    if not h and p:
        n = A - p
        beta = 2 * n
        if b >= 10:
            z = (17, 8, 3, 0)[b - 10]
            beta = min(195 - 14 * b, n + z, (14 - b) * b + 2 * z)
        costs = 2 * ((2 * (TT[66 - b] - TT[65 - b]) - 18) * n + e + 8 * p + 2 * max(0, 2 * n - beta))
    basic = ext = -costs
    for n, x, y in ((A - f - p - j, 0, 0), (p, 1, 0), (j, 0, 1)):
        if n:
            basic -= n * F[w - 2 * x - y]
            ext += n * cst(A, f, b - x, h - y, p - x, j - y)
    return (basic, ext)

def joint(q, U, A, B, lo=16, hi=18):
    M = boost(q, U, lo, hi, A, B, 5)
    old, M.cols = (M.cols, [])
    M.target = M.rhs.pop('wt')
    for v, z, c in old:
        z = c.pop('wt', 0)
        if v[0] == 'cut' and (not q):
            z += 102 * (v[1] - 24) * 5
        if v[0] == 'vertex':
            _, d, b, t, k, f, r, j = v
            h = d - b
            i = int(not f and b < 6)
            l = b - t - r
            p = (b, t, f, int(h == 0))
            gap = 4 * (66 - d) - V.B.contacts(13, 67, d, b)
            R = r + int(r > 0)
            if h:
                M.eq.add(('toI', p))
            vals = [pay(a, f, b, h, r, j) for a in range(A, B + 1)]
            for y in range(2):
                c['cost', y] = max((x[y] for x in vals))
            for s in sorted({0, min(h - j, 34 - A - i - l)}):
                C = c.copy()
                if h:
                    C['toI', p] = -s
                C['allHigh'] -= 2 * (13 - d) * s
                if U:
                    C['slackH'] -= 2 * (13 - d) * s
                C['ia'] = 2 * r * (l + s) + j * s + i * (4 * r + 3 * j + gap)
                C['ai2'] = 2 * (l + int(l > 0)) * (r + j) + 2 * j * s + f * (4 * l + 2 * s + gap * int(d < 13))
                C['ia2'] = 2 * R * (l + s) + 2 * j * s + i * (4 * r + 2 * j + gap * int(d < 13))
                need = max(0, 2 * (A - r - j) - gap * int(d < 13) // 2) + j
                for w in (3, 4, 5):
                    C['pure', w] = t * max(0, R - w * (1 - f)) - int(b == 13) * 2 * (A - r)
                    C['mix', w] = (h - j - s) * (R + j) + t * max(0, R - w * (1 - f)) - int(b >= 6 and h > 0) * need
                M.add(v + (s,), z, C)
            continue
        if v[0] in ('mark', 'bare'):
            for p, y in (v[1:], v[1:][::-1]):
                if v[0] == 'mark' and y[0] < 6 and (not y[2]):
                    c['toI', p] += 1
                if v[0] == 'bare' and p[0] >= 6 and (not y[2]) and (not p[3] or p[0] == 13):
                    for w in (3, 4, 5):
                        c['mix' if not p[3] else 'pure', w] += min(w, y[0] - y[1] + int(y[0] > y[1]))
        M.add(v, z, c)
    M.keys = sorted(set(M.rhs).union(*(set(c) for _, _, c in M.cols)), key=lambda x: (x not in M.eq, str(x)))
    M.eq.intersection_update(M.keys)
    return M

def roots(q, U, A, B, lo, hi):
    M = joint(q, U, A, B, lo, hi)
    old, M.cols = (M.cols, [])
    for v, z, c in old:
        if v[0] == 'vertex':
            _, d, b, t, k, f, r, j, s = v
            h = d - b
            m = int(f and b == 5)
            c['bip'] = m * (U - 1002) + (2 * r + j) * (13 - d) * int(h > 0)
            c['lb1'] = 64 * c['bonus'] - m * (76 * 64 // 34)
        if v[0] in ('mark', 'bare'):
            if v[0] == 'mark' and min(v[1][0], v[2][0]) >= 6:
                c['lb1'] = 64 * 126
            for p, y in (v[1:], v[1:][::-1]):
                w = y[0] + (y[0] if y[3] else 13)
                if p[0] == 5 and p[2]:
                    c['bip'] -= w * (1 + int(v[0] == 'bare'))
                    if v[0] == 'bare':
                        c['lb1'] -= F[w - 2] - F[w] - 76
        if q == 0:
            if v[0] == 'cut':
                _, a, e, D, L = v
                if D < a:
                    z -= 3 * (L - 546)
                    z -= 174 * (D - e >= 5)
            if v[0] == 'vertex' and b >= 6 and (d - b - j == 7):
                z -= 102
        M.add(v, z, c)
    M.rhs['lb1'] = 64 * 684
    M.keys = sorted(set(M.rhs).union(*(set(c) for _, _, c in M.cols)), key=lambda x: (x not in M.eq, str(x)))
    return M


def width(book):
    """Keep a separate even cap for each actual cut."""
    result={}
    for q in (8,0):
        if q:M=boost(q,0,16,22,26,34,0)
        if not q:
            from Restart import gen
            M=gen(16,22,0,0,26,34)
        for name,p in book.items():
            if not name.startswith('W'+str(q)): continue
            bounds=compute(M,p)
            for k,u in bounds.items():
                cap=1360+2*(u//(200*10**8))
                result[k]=min(result.get(k,10**4),cap)
        del M
    return result


def reprice(M,base,a,lam):
    assert lam in (-1,0,2,3,4)
    result=[]
    for v,z,c in base:
        if v[0]=='vertex':
            _,d,b,t,k,f,r,j,s=v
            if a:
                c['cost',0],c['cost',1]=pay(a,f,b,d-b,r,j)
            if lam>=0 and b>=6:
                z-=102*max(0,(0,0,0,0,2,2,3,4)[d-b-j]-lam)
        if v[0]=='cut' and lam>=0:
            z-=102*(v[1]-24)*lam
        result.append((v,z,c))
    M.cols=result


def check(book):
    caps=width(book)
    groups={}
    for name in book:
        if name.startswith('W'):continue
        q,U,A,B,lo,hi,a,lam=map(int,name[1:].split('_'))
        assert q in (0,8) and (lam==-1)==(q==8)
        assert 26<=A<=B<=34 and 16<=lo<=hi<=22 and U>0
        groups.setdefault((q,U,A,B,lo,hi),[]).append((a,lam,name))
    best={}
    for args,keys in groups.items():
        q,U,A,B,lo,hi=args
        M=roots(*args)
        base=M.cols
        # Variable-order rows must precede specialized charge rows.
        for a,lam,name in sorted(keys):
            reprice(M,base,a,lam)
            residual=compute(M,book[name])
            good=[k for k in residual if (not a or k[0]==a) and caps[k]<=U]
            print(name,len(good),sum(residual[k]<0 for k in good),flush=True)
            for k in good:
                rec=residual[k],name
                if (k,lam) not in best or rec<best[k,lam]:
                    best[k,lam]=rec
        del M,base
    return caps,best


def replay():
    caps,best=check(json.loads((HERE/'Layer.json').read_text()))
    buf=io.StringIO()
    w=csv.writer(buf,lineterminator='\n')
    w.writerow('a e D W_cap outcome worst_numerator prices'.split())
    with (HERE.parent/'Open33.csv').open() as file:
        for row in csv.DictReader(file):
            k=tuple(int(row[t]) for t in ('a','e','D'))
            a,e,d=k
            if a<26 or e<16 or e>22 or (d-e>=8 and e>=20):continue
            choices=[-1] if d-e>=8 else [0,2,3,4]
            selected=[best[k,t] for t in choices if (k,t) in best]
            limit=max(s for s,n in selected) if len(selected)==len(choices) else None
            result='excluded' if limit is not None and limit<0 else 'open'
            w.writerow([*k,caps[k],result,limit,'|'.join(name for z,name in selected)])
    path=HERE/'Layer.csv'
    if '--write' in sys.argv:path.write_text(buf.getvalue())
    assert path.read_text()==buf.getvalue()


if __name__=='__main__':
    replay()
