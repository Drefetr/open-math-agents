"""Exact small-excess replay for the order-67 lower bound of 33 highs."""
from functools import lru_cache
from pathlib import Path
import json
import subprocess
import sys
import tempfile

if not __debug__:
    raise SystemExit("Enable assertions")

import Boundary
P = Boundary.prior
V = Boundary.V
S = V.S
HERE = Path(__file__).resolve().parent
LEVELS = {0,2,3,5}
assert set(P.Q)==LEVELS

def finite():
    P.arithmetic()
    P.finite()
    for stem in ('BipWidth','Inactive','StartSix','CrossCoverage'):
        print(stem,flush=True)
        with tempfile.TemporaryDirectory() as folder:
            exe=Path(folder)/stem
            subprocess.run(['g++','-std=c++17','-O3',str(HERE/(stem+'.cpp')),'-o',str(exe)],check=True)
            subprocess.run([str(exe)],check=True)
    penalties=[2*(i*i+S.T[12][65-i])-8*i-564 for i in range(14)]
    assert all(x>=y for x,y in zip(penalties,P.THETA))
    assert penalties[13]-P.THETA[13]==6
    assert min(S.T[12][66-i]-S.T[12][65-i] for i in range(14))>=11
    assert all(14*(11-5-(9-i)//2)>=10*i for i in range(1,9))
    assert [S.T[12][61-i] for i in range(9)]==[303,289,275,261,250,237,225,213,201]

def coverage(cases):
    for e,b,t,N,U,mode,lev in cases:
        assert e in (14,16,18,20) and 24<=b<=t<=min(35,2*e-1)
        assert 1<=N<=U<=35 and mode in ('plain','slack','parity')
        if mode=='parity':
            assert (e//2)%2
        assert lev==-1 or (lev in LEVELS and b==t and 26<=t<=35)
    triples=pairs=0
    for e in (14,16,18,20):
        for T in range(24,min(2*e,36)):
            pairs+=1
            for D in range(e,e+8):
                for r in range(max(1,T-D),T-(D+4)//5+1):
                    seen={lev for j,b,t,N,U,mode,lev in cases
                          if e==j and b<=T<=t and N<=r<=U}
                    assert -1 in seen or LEVELS<=seen,(e,T,D,r,seen)
                    triples+=1
    print('Covered',pairs,'(e,T) pairs and',triples,'(e,T,D,|R|) rows.',flush=True)

@lru_cache(None)
def fee(d,b):
    return min(4*(S.T[12][66-i]-S.T[12][65-i])-36 for i in range(b,d+1))

@lru_cache(None)
def saved(j,z,small):
    """Random-order deduction, rounded down after applying the factor 102."""
    def q(i,l):
        if small and i==l:
            return 0
        if i==l==7:
            return 4
        return P.Q[i]
    return min(102*sum(P.Q[j]-q(i,l) for i in range(l,j+1))//(j-l+1)
               for l in range(min(z,j)+1))

@lru_cache(1)
def parent(e):
    return Boundary.build(0,7,e,e)

def system(case):
    from copy import copy
    e,bot,top,N,U,mode,lev=case
    src=parent(e)
    M=copy(src)
    M.cols=[]
    M.rhs=src.rhs.copy()
    M.rhs.update(cross=-7,minr=N,maxr=-U,previousScore=src.target)
    slack=mode=='slack'
    if slack:
        M.rhs.update(rLo=N,rHi=-U)
    scale=14*N*U if slack else 1
    target=scale*src.target
    if slack:
        target+=30*N*U*32
    if lev>=0:
        R0=bot-25
        M.rhs.update(large=R0,small=-R0)
        target+=scale*102*R0*lev
    M.rhs['objective']=target
    M.target=0
    local=35-bot
    for v,s,coeff in src.cols:
        c=coeff.copy()
        c['previousScore']=s
        gain=score=0
        if v[0]=='vertex':
            _,d,b,t,k,f,r,a=v
            j=d-b-a
            p=b,t,f,int(d==b)
            z=local-(b-t-r)-int(not f and b<6)
            if z<0:
                continue
            R=int(f and b==5)
            c['minr'],c['maxr']=R,-R
            c['cross']=-f*j
            score=87*(d+b)-29*j*(1-f)
            if not f and j:
                c['hinc',p]=-max(0,j-z)
            if b>=6:
                score+=116*P.Q[j]-P.penalty(b,j)
                if lev>=0:
                    c['large']=int(P.Q[j]>=lev)
                    c['small']=-int(P.Q[j]>lev)
                    score-=102*max(0,P.Q[j]-lev)
                else:
                    score-=saved(j,z,local<=6)
            if slack:
                c['rLo'],c['rHi']=R,-R
                gain+=14*N*42*R*(5-t)
                if b==13:
                    gain+=18*14*U*max(0,N-r)
                if not f and r and not a:
                    gain+=21*U*fee(d,b)*max(0,N-r)
                if not f and (a or not r):
                    gain-=21*N*16*b
                gain-=21*N*(b-r)*max(0,4*r+2*a-16)
                if f:
                    gain-=60*N*(b-t-r)*a
            else:
                score-=R*(5-t)
        if v[0] in ('mark','bare'):
            marked=v[0]=='mark'
            if marked and min(v[1][0],v[2][0])>=6:
                score=14
            for p,q in (v[1:],v[1:][::-1]):
                if marked and not p[2] and q[0]>=6:
                    c['hinc',p]+=1
                if slack and p[0]==5 and p[2]:
                    gain+=21*N*q[1]*(2 if marked else 4)
                    if marked and q[2]:
                        gain+=60*N*(q[0]-q[1])
        if v[0]=='cut':
            _,T,ex,D,L=v
            if not bot<=T<=top:
                continue
            assert ex==e and 0<=D-e<=7
            score=3*546+116*(T==24)
            if mode=='parity':
                score+=174*(D-e>=5)-174
        c['objective']=score*scale-gain
        M.add(v,0,c)
    M.keys=sorted(M.eq|set(M.rhs)|{k for _,_,c in M.cols for k in c},
                  key=lambda k:(k not in M.eq,str(k)))
    M.start=len(M.cols)
    return M

def run():
    cases=json.loads((HERE/'Cases.json').read_text())
    coverage(cases)
    summary={}
    for i,case in enumerate(cases,1):
        M=system(case)
        prices=json.loads((HERE/'prices'/f'{i:02d}.json').read_text())
        print(f'{i:02d}',*case, end=' ',flush=True)
        gap=M.verify(prices)
        e=case[0]
        n,c,g=summary.get(e,(0,0,-10**50))
        summary[e]=n+1,c+len(M.cols),max(g,gap)
    for e,(n,c,g) in summary.items():
        print(f'e={e} certificates={n} columns={c} largest_corrected_numerator={g}')
    print('Every small excess is excluded at 32 highs.')

if __name__=='__main__':
    if '--small' not in sys.argv:
        finite()
        subprocess.run([sys.executable,'-B',str(HERE/'Upper32.py')],check=True)
        Boundary.run()
    run()

