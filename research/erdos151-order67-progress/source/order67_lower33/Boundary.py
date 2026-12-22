"""Exact prices for 32 highs at small internal excess."""
from pathlib import Path
import json
import sys
if not __debug__:
    raise SystemExit("Keep assertions enabled")
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE/"Order67Lower32"))
import Check32 as prior
import AllHigh32
V = prior.prior.V
V.CASES[32] = []
V.AllHigh = AllHigh32

def keys(M):
    M.start = len(M.cols)
    M.keys = sorted(set(M.rhs).union(*(set(c) for _,_,c in M.cols)),
                    key=lambda x:(x not in M.eq,str(x)))
    assert M.eq <= set(M.keys)
    return M

def build(qmin=0,qmax=175,lo=14,hi=20,empty=False):
    M=V.system(32,14,20,24,35)
    F,G=prior.prior.deficiency()
    assert 9*58+4*76-F[17]==684
    assert min(38*w-F[w] for w in range(8,27))==-444
    assert -444-32*116+5000>=684
    old,M.cols=M.cols,[]
    n=35-(lo+qmin+4)//5
    M.rhs.update(cross=0,uncross=-qmax)
    if empty:
        M.rhs['bonus']=684
    else:
        M.rhs.update(donor=760*n,weak=760,ran=1)
    for v,s,c in old:
        if v[0]=='vertex':
            _,d,b,t,k,f,r,a=v
            h,w=d-b,d+b
            g=h-a if f else a
            if g>qmax or f and 13-d+g>qmax:
                continue
            p=b,t,f,int(h==0)
            c['cross'],c['uncross']=f*g,-f*g
            c['cent']=int(g>=2)*g-f*g
            if f and b==5:
                c['ran']=1
                if empty:
                    c['noR']=-1
            if f:
                c['recv',p]=-20-g
                c['rece',p]=-20
            charge=58+min(58,G[w]) if b>=6 and h in (2,3) else 0
            if empty:
                c['bonus']=-F[w]-charge
            else:
                c['donor']=-n*(F[w]+charge)
                c['weak']=-F[w]
        elif v[0]=='mark':
            _,x,y=v
            for p,q in ((x,y),(y,x)):
                if p[2]:
                    c['recv',p]+=12-q[0]
                    if q[2]:
                        c['rece',p]+=12-q[0]
            if min(x[0],y[0])>=6:
                if empty:
                    c['bonus']=126
                else:
                    c['donor']=126*n
        elif v[0]=='unit':
            _,p,q=v
            if p[2]:
                c['recv',p]=-1
                if q[2]:
                    c['rece',p]=-1
        elif v[0]=='bare' and not empty:
            _,x,y=v
            for p,q in ((x,y),(y,x)):
                if p[0]==5 and p[2]:
                    u=q[0]+(q[0] if q[3] else 13)
                    c['donor']-=F[u-2]-F[u]-76
        elif v[0]=='cut':
            _,T,e,D,L=v
            if not (lo<=e<=hi and T<2*e and qmin<=D-e<=qmax):
                continue
            if empty:
                if D<T:
                    continue
                c['bonus']=5000*int(2*(D-T)>=e)
        M.add(v,s,c)
    return keys(M)

def objective(name):
    M=build(8,9)
    M.rhs['wt']=M.target
    M.target={'W':1356000,'R':-4000}[name]
    old,M.cols=M.cols,[]
    for v,s,c in old:
        c['wt']=s
        value=0
        if v[0]=='vertex':
            _,d,b,t,k,f,r,a=v
            value=d+b if name=='W' else -int(f and b==5)
        M.add(v,1000*value,c)
    return keys(M)

def width(bottom,upper,n):
    M=build(8,9)
    M.rhs.update(Wmax=-upper,Wmin=bottom,Minimum=n,Bip=n*upper,More=n*upper,Boost=3*n*upper)
    for v,s,c in M.cols:
        first=gain=0
        if v[0]=='vertex':
            _,d,b,t,k,f,r,a=v
            h=d-b
            member=int(f and b==5)
            c['Wmax'],c['Wmin'],c['Minimum']=-(d+b),d+b,member
            first=n*(d+b)+member*(upper-1002)+(2*r+a)*(13-d)*int(h>0)
            if b>=6 and h in (2,3):
                gain=(2-int(a>0))*max(n-r,0)
        if v[0] in ('bare','mark'):
            for p,q in (v[1:],v[1:][::-1]):
                if p[0]==5 and p[2]:
                    first-=(2 if v[0]=='bare' else 1)*(q[0]+(q[0] if q[3] else 13))
        c['Bip']=first
        c['Boost']=3*first-gain
        c['More']=first-gain+2*n*int(v[0]=='mark' and min(v[1][0],v[2][0])>=6)
    return keys(M)

def cases():
    yield 'NoFive',build(empty=True)
    yield 'DebtTen',build(10)
    yield 'FiveCount',objective('R')
    yield 'WidthCap',objective('W')
    yield 'LowWidth',width(0,1348,5)
    yield 'MidWidth',width(1350,1350,5)
    yield 'HighWidth',width(1352,1354,1)

def run():
    for name,M in cases():
        print(name,end=' ',flush=True)
        M.verify(json.loads((HERE/(name+'.json')).read_text()))

if __name__=='__main__':
    run()
