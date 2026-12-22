"""Integer certificate for the order-24 marked boundary. No optimiser required."""
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Enable assertions")

# U,V,prices 8,9,10,intercept, penalty for a two-way failure, lower costs by marks
prices = (
    (10,10,33,40,40,60,10,(0,17,28,34,65,82,102,229,356,483,610,737,864,991)),
    (20,80,80,105,160,160,0,(0,256,448,688,992,1296,1600,2320,3040,3760,4480,5200,5920,6640)),
    (20,80,75,110,160,160,0,(0,256,463,703,1012,1321,1630,2355,3080,3805,4530,5255,5980,6705)),
    (20,80,96,121,176,192,0,(0,256,432,672,960,1248,1536,2240,2944,3648,4352,5056,5760,6464)),
)
Eadd = (0,8,14,18,24,26,28,28,30,28)
cut = (0,8,14,18,23,25,26,27,26,23)

def floors(U,V):
    ans=[]
    for d,zmax,caps in [(8,17,[21,27]),(9,13,[18,26,30]),(10,8,[24,30,33,35])]:
        options=[]
        for i in range(zmax+1):
            q=43-zmax+i
            cap=caps[i] if i<len(caps) else d*min(5,14-d)
            options.append(U*max(q,2*q-cap)+V*q)
        ans.append(min(options))
    return ans

def bills(ds,mark,shared,t,L,U,V,penalty):
    options=[]
    for (i,j),r in shared.items():
        if r>=2:
            continue
        choices=[]
        if mark[i] and mark[j]: # includes any adjacent pair
            choices.append(None)
        if max(ds[i],ds[j])<10:
            for a in range(1+int(r==1 and ds[i]==9)):
                for b in range(1+int(r==1 and ds[j]==9)):
                    choices.append((i,j,a,b))
        options.append(choices)
    for choices in product(*options):
        bare=[0]*len(ds)
        pay=[0]*len(ds)
        amount=0
        for item in choices:
            if item is None:
                continue
            i,j,a,b=item
            bare[i]+=a
            bare[j]+=b
            amount+=a*b*penalty
            for x,y,blocked in [(i,j,b),(j,i,a)]:
                if not blocked:
                    d=ds[x]
                    gain=L[d-7]-L[d-8]-(U+V)*(13-ds[y])
                    pay[x]=max(pay[x],gain//(13-d))
        if t or max(bare)<=1:
            yield sum(pay)+amount

def verify(row):
    U,V,*p,intercept,penalty,charge=row
    L=floors(U,V)
    assert L==([540,660,780] if V==10 else [2700,3200,3720])
    assert all((U+V)*d-p[d-8]>0 for d in (8,9,10))
    for k in range(14):
        for ds in combinations_with_replacement((8,9,10),k):
            D=sum(ds)
            for m in range(k+1):
                goal=sum(p[d-8] for d in ds)-intercept+charge[m]
                loss=max(0,D-24+k-m)
                simple=V*loss+U*max(0,2*loss-D)+2*V//5*max(0,sum(ds[:m])-2*loss)
                if simple>=goal:
                    continue
                assert k in (2,3)
                pairs=list(combinations(range(k),2))
                for ones in combinations(range(k),m):
                    mark=[i in ones for i in range(k)]
                    for t in range(min(ds)+1 if k==3 else 1):
                        # sum(pair-only intersections) + 2t = D - union.
                        limit=(goal-1-(2*V+U)*t)//V
                        for regions in product(range(limit+1),repeat=len(pairs)):
                            rho=sum(regions)+2*t
                            if rho<loss or sum(regions)>limit:
                                continue
                            single=[x-t for x in ds]
                            shared={}
                            for (i,j),r in zip(pairs,regions):
                                single[i]-=r
                                single[j]-=r
                                shared[i,j]=r+t
                            if min(single)<0:
                                continue
                            raw=V*rho+U*t+2*V//5*sum(single[i] for i in ones)
                            if raw<goal:
                                for price in bills(ds,mark,shared,t,L,U,V,penalty):
                                    assert raw+price>=goal,(ds,mark,t,shared,raw,price,goal)

def budget(row,B,f,blocked):
    U,V,*p,intercept,penalty,_=row
    L=floors(U,V)
    gains=[(13-d)*((U+V)*d-p[d-8])-L[d-8] for d in (8,9,10)]
    return 43*intercept+4*penalty*blocked+sum(x*y for x,y in zip(gains,[24-B+f,B-2*f,f]))

def charge(row,s):
    costs=row[-1]
    dp={0:0}
    for _ in range(s):
        nxt={}
        for k,z in dp.items():
            for j in range(max(0,9-s),14):
                nxt[k+j]=min(nxt.get(k+j,10**9),z+costs[j])
        dp=nxt
    return min(z for k,z in dp.items() if k>=cut[s])

def main():
    if len(sys.argv)==2:
        lines=Path(sys.argv[1]).read_text().splitlines()
        assert [tuple(map(int,t.split())) for t in lines]==[(s,Eadd[s],cut[s]) for s in range(1,10)]
    for row in prices:
        verify(row)
    print("Checked four integer prices")
    F=prices[0][-1]
    assert all(3*cost>=34*j for j,cost in enumerate(F))
    assert all(F[j]<=F[j+1] for j in range(13))
    assert 3*160//34==14 and 3*215//34==18 and 3*175//34==15
    assert 3*(160-127)//34 < 5 and F[7]>160
    diamond=[0,0,1]
    for n in range(3,10):
        diamond.append(max(n*n//4,n+diamond[n-3]))
    for s in range(1,10):
        small_cut=min(8*s+h-2*min(s*s//3, h*(s-h)+h*h//3+diamond[s-h]) for h in range(s+1))
        assert small_cut<=cut[s]
        assert (s*F[9-s] if s<=3 else (34*small_cut+2)//3)>215
        bound=[charge(row,s) for row in prices]
        assert bound[0]>max(budget(prices[0],24,f,True) for f in range(1,13))
        survivors=[f for f in range(1,12) if all(
            b<=budget(row,22,f,False) for b,row in zip(bound,prices))]
        print(s,Eadd[s],cut[s],bound,"107 max f",max(survivors,default=0))
        assert max(survivors)==[11,11,11,8,6,5,5,8,11][s-1]
    # Reduced E ceiling 24 at H=33 forces s=10 out, even at B_Q=20.
    assert 20+80-2*(100//3)>24

if __name__=="__main__":
    main()
