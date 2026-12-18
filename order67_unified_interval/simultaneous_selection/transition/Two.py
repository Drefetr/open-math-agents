"""Two inactive lows at original H=33. Integral price replay, see Two.md."""
import json
from collections import defaultdict, Counter
from Layer import O, roots, compute, HERE, reprice
from Normal import standard, output, read
F, _ = O.costs()


def interpolate(cols):
    start = {}
    for v, z, c in cols:
        if v[0] == 'vertex' and v[2] >= 6:
            if v[-1] == 0:
                start[v[:-1]] = c.copy()
            if v[-1] == 2 and v[:-1] in start:
                C = start[v[:-1]]
                assert all((c.get(k, 0) + C.get(k, 0)) % 2 == 0 for k in c.keys() | C.keys())
                yield (v[:-1] + (1,), z, defaultdict(int, {k: (c.get(k, 0) + C.get(k, 0)) // 2 for k in c.keys() | C.keys()}))
        yield (v, z, c)

def tied(U, adj):
    M = standard(roots(0, U, 32, 32, 18, 22))
    old, M.cols = (M.cols, [])
    for v, z, c in interpolate(old):
        if v[0] == 'vertex':
            _, d, b, t, k, f, r, j, s = v
            h = d - b
            if b >= 6 and h and (h <= 3) and (j == 0) and (s == 2) and (not adj):
                continue
            if b >= 6 and adj:
                if s == 2 and h == 2:
                    z -= 204
                c['left'] = (h - j - s) * (1 if s < 2 else -1)
                c['q3'] = (h - j - s if s == 1 else 0) - int(h == 3 and j == 0 and (s == 2))
            if not f and b < 6:
                if s != adj:
                    continue
                if adj:
                    c['pairI'] = s
                    c['noI'] = -(b - t - r)
                else:
                    c['noI'] = -s
        if v[0] == 'cut' and adj:
            z += 232
        M.add(v, z, c)
    if adj:
        M.rhs['pairI'] = 2
    M.keys = sorted(set(M.rhs).union(*(set(c) for _, _, c in M.cols)), key=lambda x: (x not in M.eq, str(x)))
    M.eq.intersection_update(M.keys)
    return M

def sharpen(U, adj, mm):
    M = tied(U, adj)
    old, M.cols = (M.cols, [])
    for v, z, c in old:
        if v[0] == 'vertex':
            _, d, b, t, k, f, r, j, s = v
            h = d - b
            if f:
                c['cutlower'] = h - j
                c['cutupper'] = j - h
            if mm == 0:
                if not f and b >= 6 and h and (not (adj and h == 2 and (s == 2))):
                    continue
                if not f and b < 6 and (not adj) and h:
                    continue
            if b >= 6 and adj:
                if h == 3 and j == 0 and (s == 2):
                    z -= 102
                if s == 1:
                    c['leaf'] = max(0, h - 5) if not j else h - j - 1
                elif h == 3 and j == 0 and (s == 2):
                    c['leaf'] = -1
        M.add(v, z, c)
    M.rhs['cutlower'] = mm
    M.rhs['cutupper'] = -7 if mm else 0
    M.keys = sorted(set(M.rhs).union(*(set(c) for _, _, c in M.cols)), key=lambda x: (x not in M.eq, str(x)))
    M.eq.intersection_update(M.keys)
    return M

def level(U):
    M = sharpen(U, 1, 2)
    old, M.cols = (M.cols, [])
    for v, z, c in old:
        if v[0] == 'vertex':
            _, d, b, t, k, f, r, j, s = v
            h = d - b
            if b >= 6 and h == 3 and (s == 2) and (j == 1):
                z -= 102
                c['uses'] = -1
            if f:
                c['uses'] = 4 * s
        M.add(v, z, c)
    M.keys = sorted(set(M.rhs).union(*(set(c) for _, _, c in M.cols)), key=lambda x: (x not in M.eq, str(x)))
    return M

def book(U):
    M = sharpen(1374, 1, 0)
    old, M.cols = (M.cols, [])
    for v, z, c in old:
        if v[0] == 'vertex':
            _, d, b, t, k, f, r, j, s = v
            h = d - b
            if f:
                ww = d + b
            elif b >= 6:
                ww = b * 2
            else:
                ww = b * 2 + 2
            c['book'] = -F[ww]
            c['bwidth'] = -ww
            c['small'] = int(h == 2 and b >= 6)
            if b >= 6:
                p = (b, t, 0, int(h == 0))
                c['root', p] = U - (4 * O.T[66 - d] if r + j else min(4 * O.T[66 - d], 18 + 4 * O.T[65 - d]))
                if h:
                    c['root', p] = U - (4 * O.T[66 - b] if r else min(4 * O.T[66 - b], 18 + 4 * O.T[65 - b]))
        if v[0] == 'bare':
            for p, y in (v[1:], v[1:][::-1]):
                if p[0] >= 6:
                    ul = y[0] + (13 if y[2] else y[0] + 2 * (y[0] < 6))
                    prev = y[0] + (13 if not y[3] else y[0])
                    c['root', p] += 2 * (prev - ul)
        if v[0] == 'mark':
            for p, y in (v[1:], v[1:][::-1]):
                if p[0] >= 6:
                    assert not p[3]
                    ul = 0
                    c['root', p] += 2 * (13 + y[0] - ul)
        M.add(v, z, c)
    M.rhs['book'] = 760
    M.rhs['small'] = 1
    M.rhs['bwidth'] = -U
    M.keys = sorted(set(M.rhs).union(*(set(c) for _, _, c in M.cols)), key=lambda x: (x not in M.eq, str(x)))
    M.eq.intersection_update(M.keys)
    return M

def pure(A, U, lo=18, hi=22):
    M = roots(0, U, A, A, lo, hi)
    old, M.cols = (M.cols, [])
    for v, z, c in old:
        if v[0] == 'vertex':
            _, d, b, t, k, f, r, j, s = v
            if not f and d != b:
                continue
            if f and d - b != j:
                continue
            c['cross'] = -int(f) * (d - b - j)
            if b >= 6 and d == b and (b >= 10):
                p = (b, t, 0, 1)
                F = (50 + int(t > 6), 36 + int(t > 6), 25, 13)[b - 10]
                c['purefloor', p] = -(2 * (34 - (b - t)) - F)
                c['pairfloor', p] = -(2 * (34 - (b - t)) - 2 * (17, 8, 3, 0)[b - 10])
        if v[0] == 'bare':
            for p, y in (v[1:], v[1:][::-1]):
                if p[0] >= 10 and p[3]:
                    r = y[0] - y[1]
                    c['purefloor', p] += r
                    c['pairfloor', p] += r + min(r, 14 - p[0])
        M.add(v, z, c)
    M.keys = sorted(set(M.rhs).union(*(set(c) for _, _, c in M.cols)), key=lambda x: (x not in M.eq, str(x)))
    M.eq.intersection_update(M.keys)
    return M


def exact_book(B, pages):
    M = book(B + 2 - 4 * pages)
    old, M.cols = M.cols, []
    for v, z, c in old:
        if v[0] == 'vertex':
            _, d, b, t, k, f, r, j, s = v
            if not f and b < 6 and (b != 5 or j or d - b != pages + 1):
                continue
            if b >= 6 and d != b:
                c['pages'] = 1
        M.add(v, z, c)
    M.rhs['ub'] = -B
    M.rhs['pages'] = pages
    M.eq.add('pages')
    M.keys = sorted(set(M.keys) | {'pages'}, key=str)
    return M


def prices():
    caps = {tuple(int(r[k]) for k in ('a','e','D')):int(r['W_cap'])
            for r in read('Layer') if r['a']=='32' and int(r['D'])-int(r['e'])<=7}
    assert len(caps)==24 and max(caps.values())<=1374
    P = json.loads((HERE/'Two.json').read_text())
    N = json.loads((HERE/'Normal.json').read_text())
    def check(M, name, lam=-1, source=P):
        if lam >= 0:
            reprice(M, M.cols, 0, lam)
        result = compute(M,source[name])
        assert set(result)==set(caps)
        print(name, sum(z<0 for z in result.values()), max(result.values()),flush=True)
        return result

    fixed=check(pure(32,1380),'one32')
    pages={}
    for B,l in [(1374,u) for u in range(1,8)]+[(1372,5),(1368,4),(1372,4)]:
        vals=check(exact_book(B,l),f'better{B}_18_{l}')
        for k,u in caps.items():
            # W = 4|bare| + 2|marked| = e+2 modulo four on a book
            if u - (u-k[1]-2)%4 <= B:
                pages[k,l]=min(pages.get((k,l),10**22), vals[k])
    full={}
    for t in (3,4):
        full[t]=check(standard(roots(0,1378,32,32,18,22)),f'st0_32_32_1378_{t}',t,N)
    tied_cases={}
    for adj in (0,1):
        for t in (0,2):
            tied_cases[adj,t]=check(sharpen(1372,adj,2),f'up1372_{adj}_2_18_{t}',t)
    extra=check(level(1368),'gr1368_20',0)
    rows=[]
    top={}
    for k,u in sorted(caps.items()):
        a,e,d=k
        scores={'pure':fixed[k],**{f'book{l}':pages[k,l] for l in range(1,8)}}
        if d-e>=2:
            assert u<=1372
            for t in (3,4):
                scores[f'lambda{t}']=full[t][k]
            for (adj,t), v in sorted(tied_cases.items()):
                z=v[k]
                if adj and not t and u<=1368:
                    z=min(z,extra[k])
                scores[f'adj{adj}_lambda{t}']=z
        top[k]=max(scores.values())
        for case,z in scores.items():
            rows.append(dict(a=a,e=e,D=d,case=case,numerator=z))
    output('Two',rows)
    return top



def replay():
    vals=prices()
    orig=read('Original3')
    parents=0
    for v in orig:
        v['two_numerator']=''
        if v['outcome']!='open':continue
        a,e,d=k=tuple(int(v[j]) for j in ('a','e0','D0'))
        top=vals[k] if a==32 else 0
        if a==32:v['two_numerator']=str(top)
        if top<0:
            v.update(outcome='Two',E='',H1='',m='',m0='')
        else:
            parents|=1<<int(v['id'])
    assert len(orig)==514 and all(v['outcome']!='open' or (int(v['a'])<32 or int(v['e0'])==18) for v in orig)
    routes=[]
    keys=set()
    for v in read('Routes3'):
        mask=int(v['parent_bits'],16)&parents
        if not mask:continue
        v.update(parent_bits=hex(mask),parents=mask.bit_count())
        keys.add(tuple(v[k] for k in ['H','a','E','D']))
        routes.append(v)
    states=read('States3')
    for v in states:
        if v['outcome']=='open' and tuple(v[k] for k in ['H','a','E','D']) not in keys:
            v['outcome']='Two'
    output('Original4',orig)
    output('Routes4',routes)
    output('States4',states)
    alive=[v for v in orig if v['outcome']=='open']
    print('Open',len(alive),len(keys),len(routes))
    for key in ['a','e0']:
        print(key,sorted(Counter(v[key] for v in alive).items()))
    print('H',sorted(Counter(k[0] for k in keys).items()))
    print('X0',min(int(v['X0_min']) for v in alive))
    print('X1',min(int(v['X_min']) for v in routes))



if __name__=='__main__':
    replay()
