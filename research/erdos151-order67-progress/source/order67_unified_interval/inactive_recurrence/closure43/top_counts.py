"""Two enumerations of high contact counts at e=28."""
from itertools import product
from pathlib import Path
import sys
import csv
def direct():
    for a,b,c,d in product(range(10),range(12),range(24),range(2)):
        n=42-a-b-c-d
        if n<0 or b+2*n+3*c+4*d!=97:continue
        N=c+d
        if N<15 or 3*c>25*(N-15):continue
        if 55*a+70*c+285*d<=1565:yield (a,b,n,c,d)
def inverse():
    for N in range(17,23):
        for L in range(2):
            if N==17 and not L:continue
            for a in range((N+L-13)//2+1):
                b=N+L-13-2*a
                if 70*N+215*L+55*a<=1565:
                    yield (a,b,42-N-a-b,N-L,L)
def main(path):
    rows=sorted(direct())
    assert rows==sorted(inverse())
    with path.open('w') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow('k0 k1 k2 k3 k4'.split())
        w.writerows(rows)
    print('e=28 contact histograms',len(rows))
if __name__=='__main__':main(Path(sys.argv[1]))

# An unhit region with no triangle-free six has order <=9. At orders 7,8,9
# remove a vertex and a minimum cover in its triangle-free neighbourhood.
def demand():
    g={i:3*i-6-max(0,25-cap) for i,cap in enumerate([25]*5+[24,18,13])}
    for d in range(6,14):
        for k in range(5):
            if k==0 and d<=7:continue  # at most 3d+1<25 contacts
            gap=min(g.get(d-k,0),3*(d-k)-6-25+13*k)
            val=(3-k)*(11-d)+gap
            val-=3*(k==4)
            assert val<=3*max(0,11-d)
            assert val<=(11,12,9,5,3,0,0,0)[d-6]
            if d>=10:assert val<=3*(d==10)
    gaps=[sum(c*(3-k)*(11-k) for k,c in enumerate(row))-252-3*row[4]
          for row in direct()]
    assert min(gaps)==18
    print('Minimum exterior demand',min(gaps))

if __name__=='__main__':demand()
