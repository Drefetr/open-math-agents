"""Check a necessary-condition profile, not a graph or a critical witness."""
from fractions import Fraction
from itertools import combinations
from Select import columns, THETA
if not __debug__:
    raise SystemExit('Enable assertions')

# multiplicity, then (bare degree, marked degree, R degree, bare into A, g)
population=[
(1, (0, 13, 0, 0, 13)), (1, (3, 10, 10, 0, 10)),
(1, (4, 9, 0, 0, 9)), (12, (4, 9, 9, 0, 9)),
(7, (5, 8, 0, 0, 8)), (2, (5, 8, 8, 0, 8)),
(10, (5, 8, 8, 1, 8)), (3, (7, 6, 0, 0, 6)),
(10, (7, 6, 0, 5, 6)), (11, (12, 0, 0, 3, 0)),
(9, (13, 0, 0, 2, 0))]

def floors(n):
    t=[91,97,104,112,120,128,136,146,157,167,178,190,201,213,225,
       237,250,261,275,289,303,319,334,350,365,381]
    h=[58*i-THETA[i] for i in range(14)]
    f=[2*(i*i+t[n-1-i-41])-n*i for i in range(14)]
    slopes=[Fraction(h[j]-h[i],f[i]-f[j]) for i,j in combinations(range(14),2)
            if f[i]>f[j]]+[Fraction(0)]
    q=max(n*min(a+p*b for a,b in zip(h,f)) for p in slopes)
    w=max(Fraction(n*min(i*i+t[n-1-i-41]-k*i for i in range(14)),n-2*k)
          for k in range((n+1)//2))
    return 4*(-(-w//1)),-(-q//1)

def check():
    data={v:(r,x) for v,r,x in columns()}
    rows=[v for m,v in population for _ in range(m)]
    scores=[sum(col) for col in zip(*(data[v][0] for v in rows))]
    assert scores[:10]==[67,33,25,14,14,0,0,0,11,38346]
    assert min(scores[10:])>=0
    assert sum(data[v][1] for v in rows)==69
    assert all(sum(v[i] for v in rows)%2==0 for i in (0,1))
    W=sum(2*b+h for b,h,*_ in rows)
    assert W==1350
    Q=scores[9]
    active=[(2*b+h,k,5-b,r) for b,h,k,r,g in rows if k]
    assert len(active)==25 and all(w==26-k and y==k-8 for w,k,y,r in active)
    assert sorted(k for w,k,y,r in active)==[8]*12+[9]*12+[10]
    # Even the minimum nonempty-child excess plus the minimum drop is too large.
    assert 14+8>14
    W1,Q1=floors(66)
    W2,Q2=floors(65)
    for w,k,y,r in active:
        assert W-2*w>=W1 and Q-58*w>=Q1
    count=0
    for x,z in combinations(active,2):
        for refund in (0,2,4): # no edge, marked, bare
            drop=2*(x[0]+z[0])-refund
            assert W-drop>=W2 and Q-29*drop>=Q2
            count+=1
    print('Single margins',W-36-W1,Q-29*36-Q1)
    print('Pair margins',W-72-W2,Q-29*72-Q2,'tests',count)
if __name__=='__main__':
    check()
