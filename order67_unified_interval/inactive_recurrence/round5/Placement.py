"""Aggregate marked incidences with all crossing totals on one table."""
from functools import cache
from Peeling import dense_cap,floor

@cache
def profiles(r,m,c):
    n=r+m
    if not n:
        return ((0,)*8,) if not c else ()
    cap=dense_cap(n,c)
    lower=floor(n,r,c)
    if lower>2*(c+cap):return ()
    out=[]
    for f in range(m+1):
        for g in range(m-f+1):
            h=m-f-g
            T=5*f+6*g+7*h
            for S in range(max(5*r,c-T,lower-c-T),min(13*r,c+2*cap-T)+1):
                if (S+T-c)%2:continue
                if floor(r,r,S)>2*S or floor(m,0,T)>2*T:continue
                for ai in range(max(0,c-T),min(c,S)+1):
                    am=c-ai
                    for im in range(min(S-ai,T-am,r*m)+1):
                        if (S-ai-im)%2:continue
                        ii=(S-ai-im)//2
                        mm=(T-am-im)//2
                        if ii>dense_cap(r,ai+im) or mm>dense_cap(m,am+im):continue
                        if floor(r,r,ai+im)>S+ai+im or floor(m,0,am+im)>T+am+im:continue
                        if am+im<5*f+4*g+3*h:continue
                        out.append((S,T,f,g,h,ai,ii,im))
    return tuple(out)

def bounds(k,x,m):
    H,a,E,D,e,j=k
    r=67-H-a
    for c in range(D-e+1):
        for S,T,f,g,h,ai,ii,im in profiles(r,m,c):
            W=18*a-2*D+e+c+S+2*max(0,6*r-S)+12*H+T+2*x+6*((x+3)//4)
            vals=dict(width=W,e=e+c,x=x,ext=e+c+S+T,D=D,T=T,S=S,u=D-e-c)
            yield vals,(c,D-e-c,m,S,f,g,h,ai,c-ai,ii,im,(T-c+ai-im)//2)

def applies(vals,tests):
    for target,cap,p in tests:
        if vals[target]*10**8>cap+sum(vals[j]*q for j,q in p):return False
    return True
