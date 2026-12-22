"""Recompute full-key transfer with exact exterior slot counts. Print CSV to stdout."""
from functools import cache
from hashlib import sha256
from itertools import product
from pathlib import Path
import csv
import sys

if not __debug__:
    raise RuntimeError('Assertions required')
KEY = 'E e D aa u m5 m6 m7'.split()
SOURCE = Path(__file__).resolve().parents[2]/'Survivors.csv'
DIGEST = '74538709d5a9c828febcf6b42c2ce9e9687df269c4a8739dbd08bac84a762b93'


@cache
def cost(k,j):
    # Check110.py marked-degree relaxation. a and b count degree eights.
    values = []
    for a,b in product(range(j+1),range(k-j+1)):
        D,L = 9*k-a-b,9*j-a
        U = 25-k+(j if j>=2 else 0)
        h = max(0,D-U)
        values.append(30*h+30*max(0,D-2*U)+12*max(0,L-2*h)+60-60*k+30*(a+b))
    return max(min(values),[60,0,0,78][min(k,3)])


@cache
def slots(u,c,m5,m6,m7):
    degrees = [5]*m5+[6]*m6+[7]*m7
    m = len(degrees)
    K = 97-u
    # No use of restoration for a deficient centre.
    N = 0 if u else 15
    dp = {(0,0,0):0}
    for p in degrees:
        nxt = {}
        for j in range(max(0,p-m+1),p+1):
            for k in range(j,j+14-p):
                charge = max(cost(k,j),102*j-90)+300*(m==1)
                for (s,t,h),v in dp.items():
                    if s+j>c or t+k>K:
                        continue
                    key = (s+j,t+k,h+(k>=3))
                    nxt[key] = min(nxt.get(key,10**9),v+charge)
        dp = nxt
    bounds = []
    for (s,t,h),v in dp.items():
        need = max(0,N-h)
        r = K-t
        if s!=c or need>42-m or not 3*need<=r<=13*(42-m):
            continue
        bounds.append(v+78*max(need,r-2*(42-m)))
    # Every mixed input here has at least one slot assignment in this relaxation.
    return min(bounds)


def report(tag,rows):
    print(tag,len(rows),'rows',sum(r['Xmask'].bit_count() for r in rows),'pairs',
          len({(r['E'],r['D']) for r in rows}),'states',
          len({tuple(r[k] for k in KEY[2:]) for r in rows}),'tuples',file=sys.stderr)


def main():
    assert sha256(SOURCE.read_bytes()).hexdigest()==DIGEST
    with SOURCE.open() as f:
        rows = [{k:int(v) for k,v in r.items()} for r in csv.DictReader(f)]
    assert len(rows)==len({tuple(r[k] for k in KEY) for r in rows})==588
    assert all(r['e']==20 and r['E'] in (16,18,20) and r['Xmask']>0 for r in rows)
    assert all(cost(k,j)>=78*(k-2) for k in range(14) for j in range(k+1))
    assert all(cost(k,j)>=210*k-690 for k in range(4,14) for j in range(k+1))
    out = csv.writer(sys.stdout,lineterminator='\n')
    out.writerow(KEY+['Xmask','retained_Xmask','reason','mixed_lower','mixed_budget'])
    kept,cut = [],[]
    floors = {}
    for r in rows:
        key = [r[k] for k in KEY]
        E,e,D,B,u,f,g,h = key
        x = y = r['Xmask']
        reason = 'untested'
        lower = budget = ''
        if B==4:
            m = f+g+h
            c = D-e-u
            assert u in (0,1) and (c==0)==(m==0)
            if u:
                assert (D,c,f,g,h) in [(21,0,0,0,0),(26,5,1,0,0),(27,6,0,1,0)]
            if m:
                assert c >= (5 if m==1 else 9 if m==2 else 3*m+2)
                lower = slots(u,c,f,g,h)
                budget = 1698-450*u
                assert lower>budget
                floors[u,m] = min(floors.get((u,m),lower),lower)
            reason = 'Deficient.md' if u else 'Mixed.md' if m else 'Pure.md'
            y = 0
        assert y&~x==0 and (B==4 or y==x)
        out.writerow(key+[x,y,reason,lower,budget])
        (kept if y else cut).append(r)
    assert (len(cut),len(kept))==(201,387)
    for tag,group in [('before',rows),('cut',cut),('after',kept)]:
        report(tag,group)
        for E in (16,18,20):
            report(tag+' E='+str(E),[r for r in group if r['E']==E])
    for u in [1,0]:
        for mixed in [False,True]:
            group = [r for r in cut if r['u']==u and (r['D']>20+u)==mixed]
            report('u='+str(u)+' mixed='+str(mixed),group)
    print('minimum slot charges (u,m)',sorted(floors.items()),file=sys.stderr)


if __name__=='__main__':
    main()
