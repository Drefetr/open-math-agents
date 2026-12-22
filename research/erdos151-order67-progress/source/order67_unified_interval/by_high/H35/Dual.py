from Model import *
SCALE=10**11
def verify(model,prices):
    rows,rhs,L,s=model
    assert len(prices)==len(L) and all(type(i)==int for i in prices)
    assert max(prices[s:])<=0
    p=dict(zip(L,prices))
    err=0
    for v,c in rows:
        diff=-c.get('B',0)*SCALE-sum(p.get(k,0)*x for k,x in c.items())
        err=max(err,diff)
    return 13000*err+sum(p[k]*x for k,x in rhs.items()),{k:p[k] for k in ('D','e','u','x','T','S')}
def upper(certificate,t):
    const,p=certificate
    b=bound(t)
    return (const+sum(x*b[k]for k,x in p.items()))//(2*SCALE)
