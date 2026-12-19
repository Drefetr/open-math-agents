"""Optional numerical discovery. No numerical feasibility status is a proof."""
from Dual import *
import json,time
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
import numpy as np

def price(model,group):
    rows,rhs,L,s=model
    ks={k:j for j,k in enumerate(L)}
    R=[];C=[];V=[]
    def put(i,k,x):
        if x:R.append(ks[k]);C.append(i);V.append(x)
    for i,(v,col) in enumerate(rows):
        for k,val in col.items():
            if k in ks:put(i,k,val)
    # Add one convex hull column per distinct right hand side
    targets=('D','e','u','x','T','S')
    opts=sorted(set(tuple(bound(t)[k]for k in targets)for t in group))
    l=len(rows)
    for i,b in enumerate(opts,l):
        for k,x in zip(targets,b):put(i,k,-x)
        R.append(len(L));C.append(i);V.append(1)
    N=l+len(opts)
    for k,x in rhs.items():put(N,k,x)
    R.append(len(L));C.append(N);V.append(1)
    A=coo_matrix((V,(R,C)),shape=(len(L)+1,N+1)).tocsr()
    z=np.array([rhs.get(k,0) for k in L]+[1])
    c=np.array([d.get('B',0) for v,d in rows]+[0]*len(opts)+[10000])
    sol=linprog(c,-A[s:-1],-z[s:-1],A[list(range(s))+[-1]],z[list(range(s))+[-1]],method='highs-ipm')
    assert sol.success,sol.message
    p=[round(float(x)*SCALE) for x in [-z for z in sol.eqlin.marginals[:-1]]+list(sol.ineqlin.marginals)]
    return p[:s]+[min(0,x) for x in p[s:]]

if __name__=='__main__':
    # Optional example. The exact checker reads the published integer
    # prices. Search parameters and scipy versions can give different ones.
    a,m,E,U,V,B=map(int,sys.argv[1:7])
    group=[t for t in inputs()[1] if t[1]==a and t[8]==m and t[2]<=E
           and bound(t)['W']<=U and bound(t)['WC']<=V]
    if len(sys.argv)>7:
        group=[t for t in group if t[2]==22 and t[4]==22 and bound(t)['W']==U]
    model=system(a,m,E,U,V,B)
    p=price(model,group)
    cert=verify(model,p)
    print('Upper B',max(upper(cert,t) for t in group),file=sys.stderr)
    print(json.dumps([(a,m,E,U,V,B),[(j,x) for j,x in enumerate(p) if x]]))
