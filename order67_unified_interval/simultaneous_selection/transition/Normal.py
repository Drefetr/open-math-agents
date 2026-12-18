"""Normalize marked high stars while preserving every low bare degree."""
import csv
import io
import json
import sys
from collections import defaultdict, Counter
from Layer import roots, HERE, compute, reprice

def standard(M):
    old, M.cols = (M.cols, [])
    init = {}
    for v, z, c in old:
        if v[0] == 'vertex':
            _, d, b, t, k, f, r, j, s = v
            h = d - b
            if not f and b >= 6 and h and (h <= 4 or k > h - 3):
                if s == 0:
                    init[v[:-1]] = c
                if j + s < 2:
                    continue
                if s and 0 < 2 - j < s:
                    zero = init[v[:-1]]
                    C = defaultdict(int)
                    for key in c.keys() | zero.keys():
                        n = (c.get(key, 0) - zero.get(key, 0)) * (2 - j)
                        assert n % s == 0
                        C[key] = zero.get(key, 0) + n // s
                    M.add(v[:-1] + (2 - j,), z, C)
            if b >= 10 and (not h):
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


def prices():
    with (HERE/'Layer.csv').open() as file:
        caps={tuple(int(r[k]) for k in ('a','e','D')):int(r['W_cap'])
              for r in csv.DictReader(file)}
    book=json.loads((HERE/'Normal.json').read_text())
    results={}
    for q,U,A,B in ((0,1378,33,33),(0,1378,32,32),(0,1380,26,31),(8,1364,26,31)):
        M=standard(roots(q,U,A,B,16,18 if q else 22))
        base=M.cols
        for t in ([-1] if q else [0,2,3,4]):
            name=f'mn33_{t}' if A==33 else f'st{q}_{A}_{B}_{U}_{t}'
            reprice(M,base,0,t)
            vals=compute(M,book[name])
            keep={k:x for k,x in vals.items() if k in caps and caps[k]<=U}
            print(name,len(keep),max(keep.values()),flush=True)
            for k,x in keep.items():
                results[k,t]=x
        del M,base
    return results


def output(name,rows):
    data=io.StringIO()
    writer=csv.DictWriter(data,fieldnames=rows[0].keys(),lineterminator='\n')
    writer.writeheader()
    writer.writerows(rows)
    path=HERE/(name+'.csv')
    if '--write' in sys.argv:path.write_text(data.getvalue())
    assert path.read_text()==data.getvalue()


def read(name):
    with (HERE/(name+'.csv')).open() as file:
        return list(csv.DictReader(file))


def replay():
    vals=prices()
    orig=read('Original2')
    parents=0
    for v in orig:
        v['numerator']=''
        if v['outcome']!='open':continue
        a,e,d=k=tuple(int(v[j]) for j in ('a','e0','D0'))
        thresholds=[-1] if d-e>=8 else [0,2,3,4]
        top=max(vals[k,t] for t in thresholds)
        v['numerator']=str(top)
        if top<0:
            v.update(outcome='Normal',E='',H1='',m='',m0='')
        else:
            parents|=1<<int(v['id'])
    assert len(orig)==514 and all(v['outcome']!='open' or int(v['a'])<33 for v in orig)
    routes=[]
    keys=set()
    for v in read('Routes2'):
        mask=int(v['parent_bits'],16)&parents
        if not mask:continue
        v.update(parent_bits=hex(mask),parents=mask.bit_count())
        keys.add(tuple(v[k] for k in ['H','a','E','D']))
        routes.append(v)
    states=read('States2')
    for v in states:
        if v['outcome']=='open' and tuple(v[k] for k in ['H','a','E','D']) not in keys:
            v['outcome']='Normal'
    output('Original3',orig)
    output('Routes3',routes)
    output('States3',states)
    alive=[v for v in orig if v['outcome']=='open']
    print('Open',len(alive),len(keys),len(routes))
    for key in ['a','e0']:
        print(key,sorted(Counter(v[key] for v in alive).items()))
    print('H',sorted(Counter(k[0] for k in keys).items()))
    print('X0',min(int(v['X0_min']) for v in alive))
    print('X1',min(int(v['X_min']) for v in routes))


if __name__=='__main__':
    replay()
