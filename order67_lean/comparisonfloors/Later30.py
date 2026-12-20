"""Reprice the H=30 shortcut on catalogue-free floors. No optimizer needed."""
import gzip
import json
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from Later import A, HERE, V, all_cases, compile_table, emit, load
import AllHigh

v = all_cases[0]
assert v.code == '000'
V.S.T = v.T
V.AllHigh = AllHigh
ARCHIVE = HERE/'Later30.json.gz'
assert sha256(ARCHIVE.read_bytes()).hexdigest() == 'f1eea1372ab4a0697629aa82f8fe6c3d87a12723f6bfad2abb10b17fe25208dd'
PRICES = json.loads(gzip.decompress(ARCHIVE.read_bytes()))

def average(M,T):
    assert M.H==30
    for v,_,c in M.cols:
        if v[0]=='vertex':
            _,d,b,t,k,f,r,a=v
            h=d-b
            width=(30-2*t)*(d+b)+2*(13-d)*(h-a)
            avg=6*width+(30-t)*(5-b)*f+t*r
            if b>=6:
                e=36-(0,8,14,16)[min(r+a,3)]
                avgmax = 1 if e<=20 else 2
                link=min(2*(h*h//4),h*k)
                avg+=6*link-min(24*T[66-d-i]+96*i+127*(i>0) for i in range(avgmax+1))
            c['average']=avg
        elif v[0]=='mark':
            _,x,y=v
            c['average']=sum(-12*(13+q[0])+q[0]-q[1]-(5-q[0])*q[2] for p,q in ((x,y),(y,x)) if p[0]>=6)
    M.keys.append('average')
    return M

def table():
    vec = [v.T[13][67-j] for j in range(13)]+[v.term[j][0] for j in range(1,13)]
    vec += [v.t[n] for n in range(51,59)]
    with TemporaryDirectory() as folder:
        exe = Path(folder)/'floor'
        compile_table(A/'Floor.cpp',exe)
        raw = subprocess.check_output([str(exe)],input=(' '.join(map(str,vec))+'\n').encode())
    assert sha256(raw).hexdigest()=='e1c0cff9c356375ac60deef87d984988930e9d29e80ef9335f27a91931b71dac'
    rows = [tuple(map(int,line.split(b','))) for line in raw.splitlines()[1:]]
    return [r for r in rows if r[1]%2==0]

def main():
    full = V.B.System(30,'excess')
    assert full.target==103
    assert full.verify(load(A/'prices'/'H30full.json')) < 0
    del full
    rows = table()
    V.deletion_table = lambda: rows
    inputs = []
    covered = []
    for lo,hi in sorted(tuple(map(int,k.split('-'))) for k in PRICES) + [(48,102)]:
        assert 18<=lo<=hi<=102 and lo%2==hi%2==0
        covered.extend(range(lo,hi+1,2))
        key = f'{lo}-{hi}'
        m = V.system(30,lo,hi,27,37)
        if (lo,hi)==(30,36):
            average(m,v.t)
        assert m.target == 87*1336
        expected = {(t,e,d) for t in range(27,38) for e in range(lo,hi+1,2)
                    if t < 2*e for d in range(e,5*t+1)}
        actual = {x[1:4] for x,s,c in m.cols if x[0]=='cut'}
        assert expected <= actual
        price = load(A/'prices'/'H30e48.json') if lo==48 else PRICES[key]
        print(key,len(expected),'required cuts',len(actual),'tested',end=' ',flush=True)
        assert m.verify(price)<0
        for j in range(1,2+(hi-14)//8):
            for n in range(53-j,67-j):
                inputs.append((12,n,v.t[n],'Floor.cpp/weighted','H30/'+key,'conditional',j))
        if 'allHigh' in m.keys:
            orders = set()
            for x,s,c in m.cols:
                if x[0]!='vertex':
                    continue
                _,d,b,t,k,f,r,a = x
                if b>=6:
                    g = (0,8,14,16)[min(3,r+a)]
                    orders.update(66-d-i for i in range(1+max(0,1+(hi-g-14)//8)))
            for n in sorted(orders):
                inputs.append((12,n,v.t[n],'AllHigh.py','H30/'+key,'conditional',''))
        if (lo,hi)==(30,36):
            orders = set()
            for x,s,c in m.cols:
                if x[0]=='vertex' and x[2]>=6:
                    _,d,b,t,k,f,r,a=x
                    e=36-(0,8,14,16)[min(r+a,3)]
                    orders.update(66-d-i for i in range(2+int(e>20)))
            for n in sorted(orders):
                inputs.append((12,n,v.t[n],'Later30.py/average','H30/'+key,'conditional',''))
        del m
    assert covered==list(range(18,103,2))
    emit('Later30Inputs.csv','cap order bound source consumer status j',inputs)

if __name__ == '__main__':
    main()
