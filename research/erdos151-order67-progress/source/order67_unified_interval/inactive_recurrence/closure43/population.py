"""One simultaneous histogram witness per surviving all-active baseline record.
Use 'python3 -B population.py H E e D' for a streaming enumeration instead.
"""
from pathlib import Path
import sys
from residual import root, write, candidates, groups, caps, prices_by_count

def pop(s,opts):
    H=s.H
    for B,u,m,p,i,j,k,x0,cost,corners in opts:
        n=i+j+k
        h=5*i+6*j+7*k
        ph=min(s.phi,H-n)
        for t,x,d,w,l in prices_by_count(H,s.a,s.E,s.D,2*B,0):
            if t>s.b13max or min(s.xhi,x)<x0:continue
            for z in range(max(0,s.b12-t),min(d,ph-t,w-t)+1):
                # t thirteens, z twelves, y elevens.
                for y in range(max(0,s.b11-t-z,(32 if H==43 else 30)-3*t-2*z),
                               min(l,ph-t-z,w-t-z)+1):
                    base=2*y+3*z+4*t
                    paid=16*(y+z)+8*t
                    start=max(0,s.plo-t-z-y,x0-base,(cost-paid+9)//10)
                    end=min(ph-t-z-y,min(x,s.xhi)-base)
                    for r in range(start,end+1):
                        X=base+r
                        # tau = sum of 9-b over all b<=9 highs.
                        light=H-n-t-z-y-r
                        theta=44*t+30*z+16*y+6*r
                        w0=18*67-s.D-u+h+2*X
                        lo=max(h-4*n,(w0-caps[H,s.a]['W_max']+1)//2)
                        hi=min(3*(n+light),(w0-s.W)//2,(29*w0-theta-s.Q)//58)
                        if H==42 and s.e==28:
                            assert B==u==n==0
                            need=18-3*r
                            lo=max(lo,6-r-2*light,(need-5*light+3)//4,(need-6*light+2)//3)
                            hi=min(hi,14*light-need)
                        lo+=(9*H+X-p-lo)%2
                        if lo>hi:continue
                        yield (s.H,s.E,s.e,s.D,B,u,m,p,i,j,k,r,y,z,t,X,lo,hi-(hi-lo)%2,
                               (h-m)//2,(9*H+X-p-lo)//2,w0-2*lo,29*(w0-2*lo)-theta)

columns='H E e D B u m p mixed5 mixed6 mixed7 n10 n11 n12 n13 X tau_first tau_last markedHH bareHH_max W_max Q_upper'
def audit(folder):
    witness=[]
    kept=[]
    for s in root:
        if s.r or s.j>1:continue
        v=next(pop(s,candidates(s)),None)
        if v:
            witness.append(v)
            kept.append(s)
    write(folder/'population.csv',columns,witness)
    write(folder/'survivors.csv','H a E e count D',groups(kept))
    for h in (43,42):
        V=[v for v in witness if v[0]==h]
        print(h,'states',len({(v[1],v[3]) for v in V}),'groups',len({v[1] for v in V}),'records',len(V))

if __name__=='__main__':
    if len(sys.argv)==2:audit(Path(sys.argv[1]))
    else:
        h,E,e,D=map(int,sys.argv[1:])
        print(columns.replace(' ',','))
        for s in root:
            if not s.r and s.j==1 and (s.H,s.E,s.e,s.D)==(h,E,e,D):
                for v in pop(s,candidates(s)):print(*v,sep=',')
