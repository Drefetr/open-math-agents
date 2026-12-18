"""Order-67 lower-frontier replay. Assertions and Python 3.10+ required."""
from pathlib import Path
from functools import lru_cache
import hashlib, json, os, subprocess, sys, tempfile
if not __debug__:
    raise SystemExit("Keep assertions enabled")
ROOT = Path(__file__).resolve().parent
PRIOR = ROOT/'prior'/'order67_lower'
sys.path.insert(0, str(PRIOR))
import Order67Lower as B
import Order67Small29 as S
import AllHigh, All31Simple, All31Light, MaxLink, TenPrice

CASES = {
    30: [(14,20),(22,28),(30,30),(32,46),(48,102)],
    31: [(20,20),(22,26),(28,28),(30,30),(32,36),(38,38),(40,46),(48,102)]
}

@lru_cache(None)
def deletion_table():
    with tempfile.TemporaryDirectory() as td:
        exe = Path(td)/'floor'
        subprocess.run(['g++','-std=c++17','-O3','-DWEIGHTED',str(ROOT/'Floor.cpp'),'-o',str(exe)],check=True)
        raw = subprocess.check_output([str(exe)])
    digest = hashlib.sha256(raw).hexdigest()
    print("Deletion table",digest,flush=True)
    assert digest == '34f6d20af8a5911d72c54a6a481f5b581bc6c5b4c0e58da31713b5ff6a92b445'
    rows = [tuple(map(int,line.split(b','))) for line in raw.splitlines()[1:]]
    return [row for row in rows if row[1]%2==0]

@lru_cache(None)
def supply(h,k,a,live):
    """Upper bounds for total units, units into A and tails outside A."""
    def metrics(v):
        rest = v.other[-(h-a):] if h>a else ()
        return (sum(v.R)+sum(v.other), sum(v.R)+sum(v.other[h-a:]),
                *(sum(max(0,x-i) for x in rest) for i in range(12)))
    spans = range(8,a+1) if live else [0]
    data = [metrics(v) for r in spans for v in MaxLink.records().get((h,k,r),())]
    return tuple(map(max,zip(*data))) if data else None

def system(H,lo,hi,bot=24,top=37):
    assert H in CASES
    S.H, S.L = H, 67-H
    # S.system discards the preliminary cut columns.
    B.losses = S.table = lambda mode: deletion_table()
    M = S.system(lo,hi,bot,min(67-H,top))
    old, M.cols = M.cols, []
    for v,score,c in old:
        if v[0]=='vertex':
            _,d,b,t,k,f,r,a = v
            h = d-b
            p = b,t,f,int(h==0)
            vals = supply(h,k,a,f)
            if not vals: continue
            if h:
                c['unit',p] = min(c['unit',p],vals[0])
                c['toA',p] = vals[1]
                c['other',p] = vals[2]
                for i in range(1,12):
                    c['tail',p,i] = min(c['tail',p,i],vals[2+i])
            if f: c['dense'] = 10*int(a>=9)-2
        if v[0]=='unit':
            _,recipient,donor = v
            c['toA' if recipient[2] else 'other',donor] = -1
        if v[0]=='cut':
            _,n,e,debt,loss = v
            assert e>=14 and 1524*e>=760*n
        M.add(v,score,c)
    M.start = next(i for i,(v,_,_) in enumerate(M.cols) if v[0]=='cut')
    keys = set(M.rhs)
    for _,_,c in M.cols: keys.update(c)
    M.keys = sorted(keys,key=lambda x:(x not in M.eq,str(x)))
    if H==31 and lo in (30,32):
        All31Simple.apply(M,hi)
    elif H==31 and lo==38:
        All31Light.apply(M,hi)
    elif hi<=30 or H==31 and hi<=46:
        AllHigh.apply(M,hi)
    assert M.eq<=set(M.keys)
    return M

def certify(M,name):
    prices = json.loads((ROOT/'prices'/(name+'.json')).read_text())
    print(name,end=' ',flush=True)
    assert M.verify(prices)<0

def objective(e,quantity,threshold,cap=None):
    M = system(31,e,e)
    M.rhs['weighted'] = M.target
    M.target = 1000*threshold
    old,M.cols = M.cols,[]
    for v,s,c in old:
        if cap is not None and v[0]=='cut' and v[3]>cap: continue
        c['weighted'] = s
        q = 0
        if v[0]=='vertex':
            _,d,b,t,k,f,r,a=v
            q={'D':f*(5-b),'W':d+b,'low':-d-b,'bare':f*r}[quantity]
        M.add(v,1000*q,c)
    M.keys.append('weighted')
    return M

def small31():
    for start,end in [(24,28),(29,36)]:
        certify(system(31,18,18,start,end),f'H31e18t{start}')
    for e,cap,upper,lower,bare in [(14,20,1366,1328,24),(16,19,1362,1330,20)]:
        certify(objective(e,'D',cap+1),f'H31e{e}D')
        for q,threshold in [('W',upper),('low',-lower),('bare',bare)]:
            certify(objective(e,q,threshold,cap),f'H31e{e}{q}')

def run():
    TenPrice.check()
    print("Maximal link records",sum(map(len,MaxLink.records().values())),flush=True)
    for H,cases in CASES.items():
        for lo,hi in [(0,0)]+cases:
            name = f'H{H}'+(f'e{lo}' if lo else 'full')
            M = system(H,lo,hi) if lo else B.System(H,'excess')
            certify(M,name)
    small31()
    print("Separate colourable restrictions at H=30",flush=True)
    subprocess.run([sys.executable,'-B',str(ROOT/'colour'/'Order67Colour30.py')],
                   env=dict(os.environ,ORDER67_LOWER=str(PRIOR)),check=True)
    print("All new integer checks passed.",flush=True)
if __name__=='__main__':
    run()
