"""Joint cuts for all-active 43 and 42. All loops are finite and integral."""
from collections import namedtuple, defaultdict
import csv
from functools import cache
import sys
from repay import HERE, read, slack
from extras import extra, big
from top import top
from regenerate import caps, header, prices_by_count
from coverage import prices

Input=namedtuple('Input',header)
cuts=read()
old=prices()
lines=defaultdict(list)
with (HERE/'tied.csv').open() as f:
    reader=csv.reader(f)
    next(reader)
    for v in reader:
        a,E,D,*line=map(int,v)
        lines[a,E,D].append(line)

@cache
def actual(a,E,D,m,n):
    return max(-((l*n-c-g*m)//scale) for c,g,l,scale in lines[a,E,D])
with (HERE/'baseline.csv').open() as f:
    reader=csv.reader(f)
    assert next(reader)==header
    root=[Input(*map(int,row)) for row in reader]
assert len(root)==2581

@cache
def mixed(m):
    if m==0:return [(0,0,0)]
    out=[]
    for n in range(1,(m-2)//3+1):
        if n<=4 and m<(0,5,9,12,15)[n]:continue
        for i in range(n+1):
            for j in range(n-i+1):
                k=n-i-j
                w=5*i+4*j+3*k
                t=10*n-w
                if not w<=m<=t or (t-m)%2 or (t-m)//2>n*n//3:continue
                if m==w and not i and j<3:continue
                out.append((i,j,k))
    return out

@cache
def heights(a,B,Z,u,m,n):
    # Return surviving (N,L) lower corners.
    H=67-a
    if any(t*Z+s*u+g*m>y for t,s,g,y in old[a]):return ()
    l=max(0,(m-3*n+3)//4,n if n<=2 else 0)
    q=H-27 if B<=1 or (a==25 and B<=3) else 0
    corners=[(max(q,l),l)]
    if a==25 and B==0:
        corners=[(15,15),(16,max(8,l)),(17,max(1,l)),(18,l)]
    if a==25 and B==1:corners=[(15,15),(16,l)]
    ok=[]
    for N,L in corners:
        if a==25 and B==0 and Z==28 and not top(u,m,n,N,L):continue
        bad=False
        for r in cuts:
            if r.a!=a:continue
            slope=min(slack(r,d) for d in range(8,13))
            excess=r.t*Z+slope*u+r.g*m+r.N*N+r.L*L+r.lam*(m-3*n)
            excess+=extra(r,n,m)+max(0,L-n)*big(r)[0]
            if excess>r.C*a+H*r.R+8*B*r.penalty:
                bad=True
                break
        if not bad:ok.append((N,L))
    return tuple(ok)

def candidates(s):
    H,a,E,e,D=s.H,s.a,s.E,s.e,s.D
    assert s.r==0 and s.j==1 and E+2*s.i==e
    cap=caps[H,a]
    for B in range(1+min(cap['AA_max'],((24 if a==24 else 30)-e)//2)):
        Z=e+2*B
        p=5*a-D-2*B
        if p<0:continue
        for u in range(D-e+1):
            m=D-e-u
            if m>cap['c_max'] or not s.slacks>>u&1 or not s.klo<=p+m<=s.khi:continue
            # Separate active cuts retaining and spending the internal bare loss.
            cost=11*E+max(E+24*s.i,6+6*m+20*s.i)-6*a
            if cost+16*B>8*p or cost>16*H:continue
            for i,j,k in mixed(m):
                n=i+j+k
                if n>min(cap['mixed_max'],H-s.plo):continue
                C=heights(a,B,Z,u,m,n)
                if not C:continue
                w=5*i+6*j+7*k
                # W_A=18a-D-u. Every non-pure high has w<=26-h.
                xmin=max(s.xlo,actual(a,E,D,m,n),(s.W-18*67+D+u-8*n+w+1)//2)
                if xmin>min(s.xhi,4*(H-n)):continue
                yield B,u,m,p,i,j,k,xmin,cost,C

def groups(rows):
    maps=defaultdict(list)
    for s in rows:maps[s.H,s.a,s.E,s.e].append(s.D)
    for key,ds in sorted(maps.items(),reverse=True):
        runs=[]
        for d in sorted(set(ds)):
            if not runs or runs[-1][1]+1<d:runs.append([d,d])
            runs[-1][1]=d
        yield (*key,len(ds),' '.join(str(i) if i==j else f'{i}-{j}' for i,j in runs))

def write(path,columns,records):
    with path.open('w') as f:
        writer=csv.writer(f,lineterminator='\n')
        writer.writerow(columns.split())
        writer.writerows(records)

def scan(folder):
    kept=[]
    records=[]
    for s in root:
        if s.r or s.j!=1:continue
        opt=list(candidates(s))
        if not opt:continue
        kept.append(s)
        # Compress by (B,u), retaining mixed-count support as bitsets.
        pool=defaultdict(list)
        for B,u,m,p,i,j,k,x,c,C in opt:pool[B,u].append((i+j+k,x,c))
        for (B,u),values in sorted(pool.items()):
            ns,xs,cs=zip(*values)
            m=s.D-s.e-u
            records.append((s.H,s.E,s.e,s.D,B,u,m,5*s.a-s.D-2*B,
                            sum(1<<n for n in set(ns)),min(xs),min(cs)))
    write(folder/'cuts.csv','H E e D B u m p mixed_mask X_floor contact_cost',records)
    for h in (43,42):
        R=[s for s in kept if s.H==h]
        print(h,'states',len({(s.E,s.D) for s in R}),'groups',len({s.E for s in R}),
              'records',len(R),'refinements',sum(t[0]==h for t in records))
        for e in sorted({s.E for s in R}):
            v=[t for t in records if t[:2]==(h,e)]
            print(' E',e,'e max',max(x[2] for x in v),'D max',max(x[3] for x in v),
                  'm max',max(x[6] for x in v),'B max',max(x[4] for x in v))
    write(folder/'groups.csv','H a E e count D',groups(kept))

if __name__=='__main__':
    from pathlib import Path
    scan(Path(sys.argv[1]))
