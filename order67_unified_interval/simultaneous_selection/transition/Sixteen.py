"""Starter bounds and additional pressure at a=25, e=16."""
import json
import tempfile
import subprocess
from pathlib import Path
from Early25 import base,check
from Order24 import HERE,V,compute


def priced(name,U,cap,seed,seven=None,six=None,starter=0):
    M = base(name,cap,U,seed)
    old,M.cols = M.cols,[]
    if name=='TwoSevens':
        M.rhs['pure13']=M.target-90
    else:
        M.rhs['starter']=M.target+starter
        M.rhs['seven']=-seven
        if six is not None:
            M.rhs['six']=-six
    for v,z,c in old:
        if v[0]=='cut':
            if v[2]!=16:
                continue
            if name=='TwoSevens':
                z -= 174*int(v[3]>=21)
        if v[0]=='vertex':
            _,d,b,t,k,f,r,a,s = v
            if f and b==5:
                z -= 2*(5-t)
            R = r+int(r>0)
            for q in (3,4,5):
                c['pure',q] = t*max(0,R-q*(1-f))-int(b==13)*2*(25-r)
        if v[0]=='bare':
            for p,y in (v[1:],v[1:][::-1]):
                if p[0]==13 and not y[2]:
                    for q in (3,4,5):
                        c['pure',q] += min(q,y[0]-y[1]+int(y[0]>y[1]))
        if name=='TwoSevens':
            c['pure13'] = z-18*int(v[0]=='vertex' and v[2]==13)
        else:
            c['starter'] = z-174*int(v[0]=='cut' and v[3]>=21)
            if v[0]=='vertex' and b>=6:
                j = d-b-a
                c['seven'] = -int(j==7)
                if six is not None:
                    c['six'] = -int(j==6)
                z -= (0,0,0,0,102,51,51,0)[j]
        M.add(v,z,c)
    M.keys = list(set(M.rhs).union(*(set(c) for _,_,c in M.cols)))
    cuts = compute(M,json.loads((HERE/(name+'.json')).read_text()))
    assert set(cuts)=={(25,16,d) for d in range(16,24)}
    print(name,U,cap,seed,max(cuts.values()),flush=True)
    assert max(cuts.values())<0


def replay():
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'pairs'
        subprocess.run(['g++','-O3','-std=c++17',str(HERE/'ColourPair.cpp'),'-o',str(exe)],check=True)
        subprocess.run([str(exe)],check=True)
    check('EarlyThree',3,0,0,0,16)
    check('EarlyWidth',7,0,0,14,16)
    check('EarlyWidth',7,0,408,12,16)
    priced('TwoSevens',1370,7,700)
    priced('SixPlural',1372,7,0,seven=0,starter=496)
    priced('SevenSix',1370,7,0,seven=1,starter=598)
    priced('SevenSingle',1370,7,0,seven=1,six=0,starter=408)
    priced('SixSparse',1372,7,0,seven=0,six=1,starter=204)


if __name__=='__main__':
    replay()
