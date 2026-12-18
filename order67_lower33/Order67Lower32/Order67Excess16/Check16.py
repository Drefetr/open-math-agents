"""Erdos 151 at order 67. Exact integer replay for H=31, e=16."""
from pathlib import Path
import json
import subprocess
import sys
import tempfile

if not __debug__:
    raise SystemExit('Keep assertions enabled')
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE/'Order67Lower30'))
import Verify as V

THETA = [0]*10 + [6,16,30,44]
# Three times the saving 2h - 4 times the expected number of spokes,
# before adjustment for missing positions. Marked degree one is impossible.
GAIN3 = {0:0, 2:4, 3:6, 4:0, 5:6, 6:0, 7:-6}

def deficiency():
    # Both comparisons after removing one live vertex have order 66.
    f = tuple(2*(i*i+V.S.T[12][65-i])-66*i for i in range(14))
    F = tuple(min(f[i]+f[w-i] for i in range(max(0,w-13),min(w,13)+1))
              for w in range(27))
    g = (0,)+tuple(F[w-1]-F[w] for w in range(1,27))
    assert min(g[1:]) == 38 and g[18] == 58 and F[18] == 84
    assert all(g[i]>=g[i+1] for i in range(1,26))
    assert 8*58+5*76-84 == 760
    assert min(58*i-THETA[i]+f[i] for i in range(14))==564
    assert 66*564 + 29*36 - 70 == 29*1336 - 546
    assert max(THETA[i]-THETA[i-1] for i in range(1,14))==14
    assert all(F[u-2]-F[u]>=76 for u in range(2,27))
    return F,g


def small(M):
    top=25
    F,g=deficiency()
    n=top-4
    for v,_,c in M.cols:
        if v[0]=='vertex':
            _,d,b,t,k,f,r,a=v
            w=d+b
            charge=58+min(58,g[w]) if b>=6 and d-b in (2,3) else 0
            c['donor1']=-n*(F[w]+charge)
        elif v[0]=='mark':
            _,x,y=v
            if min(x[0],y[0])>=6:
                c['donor1']=126*n
        elif v[0]=='bare':
            _,x,y=v
            for p,q in ((x,y),(y,x)):
                if p[0]==5 and p[2]:
                    u=q[0]+(q[0] if q[3] else 13)
                    assert 2<=u<=26
                    c['donor1']-=F[u-2]-F[u]-76
    M.rhs['donor1']=760*n
    M.keys.append('donor1')
    return M


def large(M):
    """Replace score by the second comparison and keep the first as a row."""
    M.rhs['legacy'] = M.target
    old, M.cols = M.cols, []
    for v,s,c in old:
        c['legacy'] = s
        if v[0]=='vertex':
            _,d,b,t,k,f,r,a=v
            h=d-b
            if f and d<10:
                continue  # 13-d <= D-e <= 3
            if f:
                assert s==87*(d+b)-3*THETA[b]
            s=87*(d+b)-3*THETA[b]
            if b>=6:
                assert not f and h in GAIN3
                s+=174*a-29*GAIN3[h]
        elif v[0]=='mark':
            _,x,y=v
            assert s==0
            if not x[2] and not y[2]:
                if max(x[0],y[0])<=5:
                    s-=58
                if min(x[0],y[0])>=6:
                    s+=174
        elif v[0]=='cut':
            assert s==3*546
        else:
            assert s==0
        M.add(v,s,c)
    M.start=next(i for i,(v,s,c) in enumerate(M.cols) if v[0]=='cut')
    M.keys.append('legacy')
    return M


def exterior14(M):
    """An e=14 exterior selection of at most one third of the edges."""
    M.rhs['legacy']=M.target
    old,M.cols=M.cols,[]
    for v,s,c in old:
        c['legacy']=s
        if v[0]=='vertex':
            _,d,b,t,k,f,r,a=v
            if not f:
                s=87*(d+b)-3*THETA[b]-29*(d-b-a)
            else:
                assert s==87*(d+b)-3*THETA[b]
        elif v[0]=='cut':
            assert s==3*546
        else:
            assert s==0
        M.add(v,s,c)
    M.keys.append('legacy')
    M.target-=174  # One possible extra copy among the crossing edges.
    return M


def model(lo,hi):
    M=V.system(31,16,16,lo,hi)
    M.cols=[(v,s,c) for v,s,c in M.cols if v[0]!='cut' or v[3]<=19]
    cuts={(v[1],v[2],v[3],v[4]) for v,s,c in M.cols if v[0]=='cut'}
    assert cuts=={(t,16,d,546) for t in range(lo,hi+1) for d in range(16,20)}
    return M


def run(fit=False):
    with tempfile.TemporaryDirectory() as temp:
        exe=Path(temp)/'small'
        subprocess.run(['g++','-std=c++17','-O3',str(HERE/'ExteriorSmall.cpp'),
                        '-o',str(exe)],check=True)
        subprocess.run([exe],check=True)
    total=0
    for name,lo,hi,transform in [('Small',24,25,small),('Large',26,31,large)]:
        M=transform(model(lo,hi))
        path=HERE/'prices'/(name+'.json')
        prices=M.fit() if fit else json.loads(path.read_text())
        print(f'{name} T={lo}..{hi}',end=' ',flush=True)
        assert M.verify(prices)<0
        total+=len(M.cols)
        if fit:
            path.write_text(json.dumps(prices,sort_keys=True,indent=1)+'\n')
    print(f'Both e=16 certificates passed. {total} columns in total.')
    M=V.system(31,14,14,24,27)
    M.cols=[(v,s,c) for v,s,c in M.cols if v[0]!='cut' or v[3]<=20]
    cuts={(v[1],v[2],v[3],v[4]) for v,s,c in M.cols if v[0]=='cut'}
    assert cuts=={(t,14,d,546) for t in range(24,28) for d in range(14,21)}
    exterior14(M)
    path=HERE/'prices/Exterior14.json'
    prices=M.fit() if fit else json.loads(path.read_text())
    print('Exterior corollary e=14 T=24..27',end=' ',flush=True)
    assert M.verify(prices)<0
    if fit:
        path.write_text(json.dumps(prices,sort_keys=True,indent=1)+'\n')
    print('Exterior corollary passed.')


if __name__=='__main__':
    run('--fit' in sys.argv)
