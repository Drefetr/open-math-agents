"""H39-W. Thresholds for K, refined by the number of exterior costs >=4."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import check_output,run
from hashlib import sha256
if not __debug__: raise RuntimeError('Assertions required')
here=Path(__file__).resolve().parent

def verify(f,lines):
    seen=[]
    for line in lines:
        if not line.startswith('H '):continue
        k,a,b,c,d,t=map(int,line.split()[1:])
        assert a+b+c+d+t==39 and b+2*c+3*d+4*t==k
        if f==10 and k<=105 and a+b==13:
            assert t==26 and 4*t+1>=k and 5*t>122
        elif f==10 and k<=104:
            assert k==104 and (a,b,c,d,t) in [(0,0,13,26,0),(13,0,0,0,26)]
        elif f==8 and k<=98:
            assert (k,a,b,c,d,t)==(98,0,2,15,22,0)
        else:
            assert k>=minimum(f,t)
        seen.append(line)
    assert seen
    print(f,'at five anchors,',len(seen),'histograms before parity, diameter and zero tests')
    return set(seen)

def minimum(f,t):
    return {8:(99,99,100),9:(101,102,103),10:(105,105,106)}[f][min(t,2)]

def allowed(K,B,c,n):
    if B>3:return True
    f=10 if not B else 9 if B<=2 else 8
    return any(K>=minimum(f,t)+max(0,c-4*n,c-3*n-t)
               for t in range(1 if n else 0, min(39,K//4)+1))

def replay():
    with TemporaryDirectory() as tmp:
        exe=Path(tmp)/'weight'
        def build(src):
            run(['g++','-std=c++17','-O3',str(src),'-o',str(exe)],check=True)
        build(here/'Weight28.cpp')
        direct={f: verify(f,check_output([exe,str(f)],text=True).splitlines()) for f in (8,9,10)}
        path=here.parents[1]/'active_contacts/round3/Weighted.cpp'
        code=path.read_text()
        assert sha256(code.encode()).hexdigest()=='cf14e6445c5e661d289512a62b7a220885e5e130a94f88e6db7dfa6d82a2ce85'
        assert code.count('42-a-b-c')==2
        src=Path(tmp)/'Alternate.cpp'
        src.write_text(code.replace('42-a-b-c','39-a-b-c').replace(
            'prepare();','floorWeight[5]=8+B; floorWeight[6]=13+B; floorWeight[7]=floorWeight[8]=0; B=1; prepare();'))
        build(src)
        for f,target in ((8,99),(9,102),(10,106)):
            lines=check_output([exe,str(f-8),str(target)],text=True).splitlines()
            assert verify(f,lines)<=direct[f]
            at=None
            for line in lines:
                if line.startswith('H '):at=line
                elif at=='H 104 0 0 13 26 0' and line.startswith('2 '):
                    assert int(line.split()[3])%2
                elif at=='H 98 0 2 15 22 0' and line.startswith('1 '):
                    assert line=='1 0 1 4 0'
if __name__=='__main__':replay()

def pair_bound(e,B,u):
    """H39-B. A single internal bare edge at e=36."""
    if (e,B)!=(36,1):return True
    # Delete either endpoint for the 9,14 floors, keeping the same exterior.
    K=140-e-2*B-u
    assert K<=102
    room=K-101
    if room<0:return False
    for a in range(room+1):
        for b in range(room+1):
            for x in range(u+1):
                for y in range(u-x+1):
                    d,h=13-a-x,13-b-y
                    if 13 in (d,h):
                        assert 5*13-(2*39-13)==0 and min(d,h)>=9
                        continue
                    assert d==h==12 and a==b==1 and u==0
                    cap=5*12-(2*(39-2)-(11*2+1))
                    assert cap==9
                    left=28-d-h
                    assert e+2*B-2*cap==5*left and left==4
                    assert 5*8-23==17 and 3*5+4>17
                    assert left*13>2*(d+h-2)
    return False
