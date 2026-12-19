"""A second neighbourhood deletion at every pure root of the same host."""
from Terminal import tangent, unit
from functools import cache
rates=(0,100,175,250)
@cache
def bill(n,b,p,beta,count):
    return min(4*tangent(66-b-i,n-p-i,beta)+2*unit*(0,9,19)[i]+32*beta*i
               for i in range(count+1))

def charges(rows,a,m,hit,U):
    r=31-a
    n=31+m
    Y=36-m
    for v,d in rows:
        kind=v[0]
        if kind not in ('Y','A','I','M','C','edge'):continue
        if kind=='Y':
            _,b,p=v
            # At most two additional deletions, one after any active has gone.
            rem=0 if p>=r+m+hit else 1 if p>r+m or hit<=2 else 2
            base=bill(n,b,p,0,rem)
            diff=bill(n,b,p,0,0)-base
            rate=diff//max(1,p-hit+1)
            # Integer coefficient of an active neighbour below rounds up.
            d['sh',b,p]=-((-unit*U+base-rate*(hit-1))//unit)
            for beta in rates:
                low=bill(n,b,p,beta,rem)
                delta=bill(n,b,p,beta,0)-low
                d['all',beta]=unit*Y*2*b-low+(hit-1)*(delta//max(1,p-hit+1))
        if kind in ('A','I','M'):
            for beta in rates:
                d['all',beta]=Y*(unit+2*beta)*d['width']
        if kind=='C':
            _,b,p,K,u,h,R=v
            rem=0 if p>=r+m+hit else 1 if p>r+m or hit<=2 else 2
            rate=(bill(n,b,p,0,0)-bill(n,b,p,0,rem))//max(1,p-hit+1)
            d['sh',b,p]=-2*(2*u+h)-(rate//unit if K=='A' else 0)
            for beta in rates:
                delta=bill(n,b,p,beta,0)-bill(n,b,p,beta,rem)
                d['all',beta]=-2*unit*(2*u+h)-4*beta*(u+h+R)
                if K=='A':d['all',beta]-=delta//max(1,p-hit+1)
        if kind=='edge':
            _,b,p,z,q=v
            for beta in rates:
                d['all',beta]=-4*unit*(b+z)-4*beta*(p+q)
