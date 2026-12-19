"""Unpruned access to edge and degree variables before the price tests."""
from Verify import *
from Placement import profiles
from itertools import combinations_with_replacement

def exterior(k,x,m):
    """One simultaneous boundary table and all compatible degree multisets.

    This is an outer projection. Profiles need not lift to simple graphs.
    Equal degree permutations, including those over A, are interchangeable
    at this step. A labels split into internal, crossing and unused slots.
    """
    H,a,E,D,e,j=k
    r=67-H-a
    if x>4*(H-m):return
    for c in range(D-e+1):
        for S,T,f,g,h,ai,ii,im in profiles(r,m,c):
            lows=[(b,l) for b in range(6) for l in range(max(5,6-b),14-b)]
            for I in combinations_with_replacement(lows,r):
                if sum(l for b,l in I)!=S:continue
                for m5plus in range(f+1):
                    for m5top in range(m5plus+1):
                        for m6top in range(g+1):
                            M=((6,5),)*(f-m5plus)+((7,5),)*(m5plus-m5top)+((8,5),)*m5top
                            M+=((6,6),)*(g-m6top)+((7,6),)*m6top+((6,7),)*h
                            yield dict(I=I,M=M,AI=ai,AM=c-ai,II=ii,IM=im,MM=(T-c+ai-im)//2,
                                       u=D-e-c,t=sum(5-b for b,l in I),sI=sum(13-b-l for b,l in I))

def slots():
    for k,(_,mask) in domain().items():
        if not mask:continue
        H,a,E,D,e,j=k
        r=33-a
        for m in range(15):
            sub=mask%(2<<(4*(H-m)))
            if not sub:continue
            c=cut(r,m)
            if c>D-e:continue
            yield (*k,m,sub,c,D-e-c,max(0,a-(D-e-c)))

if __name__=='__main__':
    for k,(_,v) in domain().items():
        if v and k[1]==33 and k[2]==18 and k[3]==23 and k[4]==18:
            print(k,*exterior(k,84,1),sep='\n')
