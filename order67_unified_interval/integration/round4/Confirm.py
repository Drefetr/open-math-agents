"""Forward check of generalized prices, independent of the top-down recursion."""
import csv, gzip, sys
from collections import defaultdict
from functools import cache
from pathlib import Path

if not __debug__:
    raise RuntimeError('Enable assertions')
ROOT=Path(__file__).resolve().parents[2]
rates=[(0,0),(0,78),(36,42),(60,18),(72,6),(78,0)]
infinity=10**7

def cost(k,j):
    # Direct two-degree version, avoiding the table-generation DP.
    lo=infinity
    for a in range(j+1):
        for b in range(k-j+1):
            U=25-k+(j if j>=2 else 0)
            d=9*k-a-b
            h=max(0,d-U)
            charge=30*(h+max(0,d-2*U))+12*max(0,9*j-a-2*h)+60-60*k+30*(a+b)
            lo=min(lo,charge)
    return max(lo,[60,0,0,78][min(k,3)])

C={(k,j):cost(k,j) for k in range(14) for j in range(k+1)}

@cache
def step(p,m):
    # Minimise each slope separately. For fixed j, cheapest signed
    # adjustment at each consumption of the total overflow above three.
    out=[]
    for j in range(max(0,p-m+1),p+1):
        ks=range(j,j+14-p)
        slopes=[min(C[k,j]-s*(k-2)-t*(k>=3) for k in ks) for s,t in rates]
        by={}
        for k in ks:
            z=max(k-3,0)
            delta=C[k,j]-([60,0,0,78][k] if not z else 30+240*z)
            by[z]=min(by.get(z,infinity),delta)
        out.append((j,slopes,by))
    return out

def forward(seq,maxc,weighted):
    m=len(seq)
    rows={0:[0]*len(rates)}
    dp={(0,0,0):0} if weighted else {}
    for p in seq:
        tr={}
        td={}
        for j,costs,by in step(p,m):
            for i,values in rows.items():
                if i+j>maxc:continue
                slot=tr.setdefault(i+j,[infinity]*len(rates))
                for index,v in enumerate(costs):
                    slot[index]=min(slot[index],values[index]+v)
            for (i,count,total),v in dp.items():
                if i+j>maxc:continue
                for z,delta in by.items():
                    if total+z>10:continue
                    k=i+j,count+(z>0),total+z
                    td[k]=min(td.get(k,infinity),v+delta)
        rows,dp=tr,td
    return rows,dp

def main(out):
    patterns=defaultdict(dict)
    for B in (2,3):
        for line in (out/f'w{B}').read_text().splitlines():
            H,a,b,d,t,L=map(int,line.split()[1:])
            assert L+109-2*B-H<=10
            if a+b+d==27 and a+b>=6:continue
            for K in range(H,110-2*B):
                R=K-H
                if R>9*L:continue
                for i in range(L+1):
                    for z in range(i,i+R+1):
                        k=B,K
                        v=60*a+78*t+270*L+240*R
                        patterns[k][i,z]=min(patterns[k].get((i,z),infinity),v)
    groups=defaultdict(set)
    with gzip.open(out/'Masks42.csv.gz','rt') as file:
        for row in csv.DictReader(file):
            if int(row['baseline_Xmask'])==0 or row['reason'] in ('four_bare','pure'):continue
            E,e,D,B,u,f,g,h=map(int,(row[k] for k in 'E e D aa u m5 m6 m7'.split()))
            seq=(5,)*f+(6,)*g+(7,)*h
            groups[seq].add((E,e,D,B,u,D-e-u,row['reason']))
    checks=0
    received=defaultdict(list)
    saved=defaultdict(int)
    for seq,items in groups.items():
        rows,dp=forward(seq,max(item[5] for item in items),any(item[3] in (2,3) for item in items))
        for E,e,D,B,u,c,expected in items:
            K=125-e-2*B-u
            cap=19770-1218*B-660*e-450*u-300*(len(seq)==1)
            low=max((v+s*(K-84)+15*t*(B<=4) for v,(s,t) in zip(rows.get(c,()),rates)),default=infinity)
            if low>cap:r='rate25'
            elif B in (2,3) and not any(v+dp.get((c,i,z),infinity)<=cap
                                          for (i,z),v in patterns[B,K].items()):
                r='profile25'
            else:r='pass110' if e==20 else 'carry'
            assert r==expected,(E,e,D,B,u,seq,expected,r)
            received[E,e,D].append((B,u,K,c,len(seq)))
            if r in ('pass110','carry'):
                saved[E,e,D]+=1
            checks+=1
    print('forward price checks',checks,'mixed populations',len(groups))
    assert checks==15436 and len(groups)==267
    assert received.keys()-saved.keys()=={(16,16,57),(18,18,55)}
    assert saved[16,18,57]==4 and not any((E,D)==(18,55) for E,e,D in saved)
    from collections import Counter
    cert=Counter()
    for E,e,D in received.keys()-saved.keys():
        for B,u,K,c,m in received[E,e,D]:
            J=max(z for i,z in patterns[B,K])
            assert c>3*m+J
            cert[E,e,D,B,u,c-3*m,J]+=1
    assert cert=={(16,16,57,2,2,6,3):9,(16,16,57,3,0,11,10):20,
                  (18,18,55,2,1,3,2):3,(18,18,55,2,2,2,1):1}
    print('capacity certificates',sorted(cert.items()))

if __name__=='__main__':
    main(Path(sys.argv[1]))
