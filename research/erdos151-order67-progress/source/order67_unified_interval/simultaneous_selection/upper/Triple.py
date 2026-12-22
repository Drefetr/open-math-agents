"""Simultaneous root and exterior scores in the original 33-high host."""
import csv
import json
from pathlib import Path
import Upper40 as B
U=B.U
HERE=Path(__file__).resolve().parent
if not __debug__:
    raise SystemExit("Enable assertions")

def model(low,e,lo,hi,debt,cap,three):
    M=B.columns(U.table,14,46)
    B.high(M,e)
    B.clip(M)
    old,M.cols=M.cols,[]
    if three:
        assert cap<=7
        M.rhs['legacy']=M.target
    for v,s,c in old:
        if three:
            c['legacy']=s
        if v[0]=='vertex':
            _,d,b,t,k,f,r,a=v
            h=d-b
            g=h-a if f else a
            if g>cap or f and 13-d+g>cap:
                continue
            p=b,t,f,int(h==0)
            c['cent']=int(g>=2)*g-f*g
            if f:
                c['recv',p]=-20-g
                c['rece',p]=-20
            if three:
                j=h-a
                s=87*(d+b)-29*j*(1-f)
                if b>=6:
                    assert 0<=j<=7
                    s+=116*U.Q[j]-U.phi(b,j)
        if v[0]=='mark':
            _,x,y=v
            for p,q in ((x,y),(y,x)):
                if p[2]:
                    c['recv',p]+=12-q[0]
                    if q[2]:
                        c['rece',p]+=12-q[0]
            if three:
                s=14*int(min(x[0],y[0])>=6)
        if v[0]=='unit':
            _,p,q=v
            if p[2]:
                c['recv',p]=-1
                if q[2]:
                    c['rece',p]=-1
        if v[0]=='cut':
            _,t,z,d,L=v
            if not (low<=z<=e and debt<=d-z<=cap and lo<=t<=hi):
                continue
            if three:
                assert L<=736 and s==3*L
                s+=174*(d>=z+5)
        M.add(v,s,c)
    M.start=len(M.cols)
    M.keys=sorted(set(M.rhs).union(*(set(c) for _,_,c in M.cols)),key=lambda x:(x not in M.eq,str(x)))
    return M


def terminal(j):
    T=B.V.S.T[12]
    n=67-j
    f=[2*(i*i+T[n-1-i])-n*i for i in range(14)]
    h=[58*i-U.THETA[i] for i in range(14)]
    best=0
    for i in range(14):
        for k in range(i+1,14):
            a,b=h[k]-h[i],f[i]-f[k]
            if b>0:
                z=min(v*b+w*a for v,w in zip(h,f))
                best=max(best,(n*z+b-1)//b)
    return (1336-52*j)*29-best


# e, first active order, lower and upper D-e, exterior selection, upper numerator
CASES=[
    (26,24,0,7,True,-8903481362),
    (26,24,8,12,False,-366994000369),
    (28,24,0,7,True,-5280652767),
    (28,24,8,9,False,-62607193120),
    (32,28,0,2,True,-6390574553),
    (30,25,0,6,True,-132724990345),
]

def replay():
    assert [terminal(j) for j in (1,2,3)]==[12,63,56]
    assert min(534*j+terminal(j) for j in (2,3))>736
    with (HERE/'Profiles33.csv').open(newline='') as stream:
        open_rows={(int(r['T']),int(r['e']),int(r['D'])) for r in csv.DictReader(stream)
                   if r['outcome']=='open'}
    for e,lo,debt,cap,three,expected in CASES:
        M=model(e,e,lo,34,debt,cap,three)
        cuts={tuple(v[1:4]) for v,_,_ in M.cols if v[0]=='cut'}
        assert cuts=={(a,e,d) for a in range(lo,35) for d in range(e+debt,e+cap+1)}
        name=f'Triple{e}' if three else f'Boundary{e}'
        p=json.loads((HERE/(name+'.json')).read_text())
        assert M.verify(p)==expected
        print(name,'removed',len(cuts & open_rows),flush=True)
        open_rows-=cuts
    assert not any(e in (26,28,30,32) for a,e,d in open_rows)

if __name__=='__main__':
    replay()
