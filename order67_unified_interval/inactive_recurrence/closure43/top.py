"""Strengthen row t=665 for the clean top layer, no optimiser."""
from itertools import combinations_with_replacement as multisets, product
from repay import read, floor, slack
from extras import big
r=next(r for r in read() if r.t==665)
assert r.U==r.V==30 and r.a==25 and r.R==55 and r.N==58
def verify():
    # At three bare contacts the three pair intersections include the
    # triple region three times. This is exactly eta + T.
    x={d:floor(25,d,30,30) for d in range(8,14)}
    def charge(ds,h,i):
        d=ds[i]
        gains=[0]
        js=[j for j in range(3) if j!=i and h[3-i-j]<=1]
        for j in js:gains.append(x[d+1]-x[d]-60*(13-ds[j]))
        if len(js)==2 and d<=11:
            gains.append(x[d+2]-x[d]-60*sum(13-ds[j] for j in js))
        return max(gains)*(60//(13-d))
    for ds in multisets(range(8,13),3):
        target=sum(r[d-5] for d in ds)-55+70
        assert target<=180
        for h in product(range(6),repeat=3):
            if sum(h)<sum(ds)-22 or sum(h)>=6:continue
            paid=sum(charge(ds,h,i) for i in range(3))
            assert 60*30*sum(h)+paid>=60*target,(ds,h)
    assert big(r)[0]==227
    assert min(slack(r,d) for d in range(8,13))==455
    # When just one high is mixed, every marked single can be selected.
    for m in (5,6):
        best=10**9
        for k in range(m,14):
            for ds in multisets(range(8,13),k):
                D=sum(ds)
                price=sum(r[d-5] for d in ds)-55+58
                for union in range(26-k+m):
                    eta=D-union
                    if 30*eta-price>=best:continue
                    for T in range(max(int(m==6),D-2*union),D+1):
                        # A nonbipartite six-link contains a C5. The sixth
                        # position meets it once or twice. In the first case
                        # there is a marked singleton, in the second T>=2.
                        M=max(0,sum(ds[:m])-2*eta+T,2*int(m==6)-T)
                        best=min(best,30*(eta+T)+30*M-price)
        print('single mixed charge',m,best)
        assert best=={5:412,6:597}[m]
    assert 25*r.C+42*r.R-28*r.t==1565

def top(u,m,n,N,L):
    if n>1 or m not in (0,5,6):return True
    # One heavy position may be the mixed high, which has >=5 contacts.
    return 455*u+58*N+12*(N-n)+215*max(0,L-n)+{0:0,5:412,6:597}[m]<=1565

if __name__=='__main__':verify()
