"""Independent checks of convolution optima, using multisets and dense arrays."""
from itertools import combinations_with_replacement

def verify_inactive(cost,tables):
    for r,original in enumerate(tables):
        result={}
        for xs in combinations_with_replacement(cost,r):
            delta=sum(xs)
            val=sum(cost[x] for x in xs)
            if delta not in result or result[delta]<val:result[delta]=val
        assert result==original


def verify_active(cost,tables,n):
    import numpy as np
    assert max(map(abs,cost.values()))*(n+1)<2**61
    sentinel=-(2**62)
    a=np.full((79,5*n+1),sentinel,dtype=np.int64)
    a[0,0]=0
    for k in range(1,n+1):
        b=np.full_like(a,sentinel)
        for (x,y),weight in cost.items():
            v=b[x:,y:]
            src=a[:v.shape[0],:v.shape[1]]
            np.maximum(v,src+weight,out=v,where=src!=sentinel)
        a=b
        if k>=24:
            xs,ys=np.nonzero(a!=sentinel)
            assert len(xs)==len(tables[k])
            assert all(tables[k][i,j]==int(a[i,j]) for i,j in zip(xs.tolist(),ys.tolist()))
