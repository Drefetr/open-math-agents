"""Extra charges at k>=4, using only the generic capacity bound."""
from functools import cache
from repay import read
from itertools import combinations_with_replacement

@cache
def big(r):
    # Sweep k=4..13 for each possible number of marked contacts at a high.
    # For fixed k,j,D,D_min(j) maximise total price before minimising the gap.
    out=[10**8]*8
    for k in range(4,14):
        for ds in combinations_with_replacement(range(8,13),k):
            D=sum(ds)
            raw=sum(r[d-5] for d in ds)-r.R+r.N+r.L
            M=0
            for j in range(min(7,k)+1):
                cap=r.a-(k if j<2 else k-j)
                eta=max(0,D-cap)
                bound=r.V*eta+2*r.V*max(0,M-2*eta)//5+r.U*max(0,D-2*cap)
                price=raw+r.g*j+r.lam*(j-3*(j>0))
                out[j]=min(out[j],bound-price)
                if j<k:M+=ds[j]
    assert min(out)>=0
    return tuple(out)

@cache
def extra(r,n,m):
    if not n:
        return 0 if not m else 10**8
    if not 0<=m<=7*n:return 10**8
    return min(extra(r,n-1,m-j)+(big(r)[j] if j>=4 else 0) for j in range(8))

if __name__=='__main__':
    for i,r in enumerate(read(),1):
        print(i,*big(r))
