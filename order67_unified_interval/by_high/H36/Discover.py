"""Optional LP discovery for H36. The integer replay does not import SciPy.

Run with an output directory outside the checkout. The generated JSON files
are candidates. Check them in a scratch checkout with Replay.py --write.
"""
from collections import defaultdict
from pathlib import Path
import gzip
import json
import sys

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

from Domains import orders, placements, planes, value
from Prices import basis, sharpen, detailed, summed, end, layer, group, width_C, SCALE


def search(model,vs,final=False):
    # Maximise 2B in a relaxation taking the convex hull of the exact
    # right sides. One artificial column makes an infeasible group priceable.
    rows,labels,s,rhs=model
    m=len(labels)
    ix={k:i for i,k in enumerate(labels)}
    omit={'width'} if final else {'width','B'}
    R,C,V=[],[],[]

    def put(i,j,x):
        if x:
            R.append(i)
            C.append(j)
            V.append(x)

    for j,(_,col) in enumerate(rows):
        for k,x in col.items():
            if k not in omit:
                put(ix[k],j,x)
    opts=sorted(set(tuple(v.items()) for v in vs))
    for j,v in enumerate(opts,len(rows)):
        for k,x in v:
            put(ix[k],j,-x)
        put(m,j,1)
    n=len(rows)+len(opts)
    z=np.array([rhs.get(k,0) if k!='upper' and k not in omit else 0
                for k in labels]+[1])
    for i,x in enumerate(z):
        put(i,n,x)
    A=coo_matrix((V,(R,C)),shape=(m+1,n+1)).tocsr()
    costs=[d.get('B',0) for _,d in rows]+[0]*len(opts)+[10000 if final else 1000]
    eq=list(range(s))+[m]
    for method in ('highs-ipm','highs-ds'):
        sol=linprog(costs,-A[s:m],-z[s:m],A[eq],z[eq],method=method)
        if sol.success:
            break
    assert sol.success,sol.message
    p=[round(float(x)*SCALE) for x in sol.eqlin.marginals[:-1]]
    p.extend(max(0,round(-float(x)*SCALE)) for x in sol.ineqlin.marginals)
    bill=planes(*model,p,SCALE)
    return p,[-value(bill,v)//(2*SCALE) for v in vs]


def regular(key,vs):
    g=key[:4]
    n=layer(key)
    chain=[]
    U=max(-v['upper'] for v in vs)
    V=max(width_C(g,v) for v in vs)
    B=140
    while B>=0:
        model=(basis,sharpen,detailed,summed)[n](*g,U,B,*([V] if n else []))
        p,bs=search(model,vs)
        chain.append([U,B,V,p])
        assert max(bs)<B, (key,B,max(bs))
        B=max(bs)
    return [key,n,chain]


def final(K,lo,hi,options):
    vs=[options[x] for x in range(lo,hi+1)]
    chain=[]
    B=65
    while vs:
        U=max(-v['upper'] for v in vs)
        p,bs=search(end(31,0,1,1,U,B,534,K),vs,True)
        chain.append([U,B,p])
        assert max(bs)<B, (K,lo,hi,B,max(bs))
        B=max(bs)
        vs=[v for v,b in zip(vs,bs) if b>=0]
    return [K,lo,hi,chain]


def main(dest):
    dest.mkdir(parents=True,exist_ok=True)
    groups=defaultdict(list)
    doubles={}
    for t,v in placements():
        a,E,_,_,j=t[0]
        if not any(a-n>=j-1 for n in orders(a,E)):
            continue
        key=group(t,v)
        if key is None:
            doubles[t[1]]=v
        else:
            groups[key].append(v)
    assert len(groups)==50 and len(doubles)==20
    def save(name,data):
        raw=json.dumps(data,separators=(',',':')).encode()
        with (dest/name).open('xb') as f:
            f.write(gzip.compress(raw,mtime=0))
        print(name,len(data),'groups',sum(len(v[-1]) for v in data),'prices',flush=True)
    intervals=[(6,85,104),(7,85,99),(7,100,104),(8,85,104),(9,85,104)]
    save('Closure.json.gz',[final(*g,doubles) for g in intervals])
    save('Separation.json.gz',[regular(k,vs) for k,vs in sorted(groups.items())])


if __name__=='__main__':
    if len(sys.argv)!=2:
        raise SystemExit('Usage: python3 -B Discover.py OUTDIR')
    main(Path(sys.argv[1]))
