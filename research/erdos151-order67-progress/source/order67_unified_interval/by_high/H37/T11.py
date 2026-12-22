"""Additional weighted comparisons after deleting a pure closed neighbourhood."""
from functools import cache

T11 = dict(enumerate((93,100,109,119,128,138,148,158,168,179,
                      191,203,216,229,241,255,269,283,299,316,316),39))

@cache
def point(n,x):
    return min(2*(k*k+T11[n-1-k])-n*k+x*k for k in range(13))

@cache
def cost(n,d,p,g,a,b):
    r=66-d
    def term(i):
        return 2*point(r-i,a)*(n-p-i)+2*point(r-i,b)*(r-n+p)+18*i*a
    return term(0) if p>=g else min(term(0),term(1))

def add(c,v,r,m,g,n,Y):
    kind=v[0]
    for a,z in [(50,38),(48,40),(47,40),(52,38)]:
        key=('res',a,z)
        if kind in ('A','M','I'):
            _,b,h,R=v
            c[key]=Y*a*(2*b+h)
        if kind=='Y':
            _,d,p=v
            c[key]=Y*z*2*d-cost(n,d,p,g,a,z)
        if kind=='edge':
            _,d,p,u,q=v
            c[key]=-4*z*(u+d)-2*(a-z)*(p+q)
        if kind=='C':
            _,d,p,k,b,h,R=v
            pen=max(((cost(n,d,p,g,a,z)-cost(n,d,p,g+j,a,z)+j-1)//j
                     for j in range(1,min(r+m,p)+1)),default=0)
            c[key]=-2*z*(2*b+h)-2*(a-z)*(h+b+R)+(pen if k!='A' else 0)
