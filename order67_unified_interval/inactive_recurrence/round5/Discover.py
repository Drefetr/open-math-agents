"""Optional price search. Only integer inequalities are used in Verify.py."""
from Verify import *
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

def price(sys,target='width'):
    rows,rhs,labels,s=sys
    ks={k:j for j,k in enumerate(labels)}
    R=[];C=[];V=[]
    for i,(x,c) in enumerate(rows):
        for k,val in c.items():
            if k in ks:R.append(ks[k]);C.append(i);V.append(val)
    for k in rhs:
        if k in ks and ks[k]>=s:R.append(ks[k]);C.append(len(rows));V.append(1000)
    for k in ('A','I','Y','M','T','u','D','e','x','B'):
        if k in ks and ks[k]<s:R.append(ks[k]);C.append(len(rows));V.append(rhs.get(k,0))
    A=coo_matrix((V,(R,C)),shape=(len(labels),len(rows)+1)).tocsr()
    b=np.array([rhs.get(k,0) for k in labels])
    c=np.array([(-d.get('width',0) if target=='width' else d.get(target,0)) for x,d in rows]+[100000])
    ans=linprog(c,-A[s:],-b[s:],A[:s],b[:s],method='highs')
    assert ans.success, ans.message
    p=[round(float(x)*scale) for x in [-z for z in ans.eqlin.marginals]+list(ans.ineqlin.marginals)]
    return p,verify(sys,p,target)

def search(g):
    U,B=1478,135
    pars=params(g)
    result=[]
    for i in range(30):
        sys=system(g,U,B,pars)
        p,w=price(sys)
        if w<U:
            result.append(['width',p])
            U=w//2*2
            if U<0:break
        else:
            p,t=price(sys,'B')
            if t<2*B:
                result.append(['B',p])
                B=t//2
                if B<0:break
            else:break
    print(g,pars['e'],len(result),U,B,flush=True)
    return g,result

if __name__=='__main__':
    from multiprocessing import Pool
    G=list(groups())
    with Pool(5) as pool:
        data=pool.map(search,G,chunksize=1)
    (HERE/'Proof.json.gz').write_bytes(gzip.compress(json.dumps(data,separators=(',',':')).encode(),mtime=0))
