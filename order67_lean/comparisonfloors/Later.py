"""H=30..32 floor sensitivity. Run python3 -B Later.py with g++ and assertions."""
import csv
from array import array
from collections import Counter
from contextlib import redirect_stdout
from functools import lru_cache
from hashlib import sha256
from io import StringIO
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

if not __debug__:
    raise SystemExit("Enable assertions")
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
L = ROOT / 'order67_lower33'
B = L / 'Order67Lower32'
E = B / 'Order67Excess16'
A = E / 'Order67Lower30'
h = sha256()
for path in sorted(L.rglob('*')):
    if path.suffix in {'.cpp','.py','.lean','.json'} or path.name == 'Replay.txt':
        h.update(path.relative_to(L).as_posix().encode()+b'\0'+sha256(path.read_bytes()).digest())
assert h.hexdigest() == '6a70c668da7a70ced1ad85a41f767a01131afb2cc888b4574a29ca07aa4046bc'
sys.path.insert(0,str(L))
import Check33 as C
import Upper32 as U
V = C.V
P = C.P.prior
assert V.ROOT == A and U.BASE == A
for module in ('Order67Lower','Order67Small29','Order67LowerFloors'):
    p = Path(sys.modules[module].__file__)
    assert p.parent == A/'prior'/'order67_lower'
    assert p.read_bytes() == (ROOT/'order67_lower'/p.name).read_bytes()

THETA = C.P.THETA
SCALE, LIMIT = V.B.SCALE, V.B.LIMIT
assert THETA == U.THETA == [0]*10+[6,16,30,44]

def terminal(t, j):
    n = 67-j
    f = [2*(i*i+t[n-1-i])-n*i for i in range(14)]
    h = [58*i-THETA[i] for i in range(14)]
    choices = []
    for i in range(14):
        for k in range(i+1,14):
            a,b = h[k]-h[i], f[i]-f[k]
            if a<0 or b<=0:
                continue
            c = min(h[x]*b+f[x]*a for x in range(14))
            choices.append((-((-c*n)//b),a,b,c))
    r,a,b,c = max(choices)
    assert r>0 and (r-1)*b < n*c <= r*b
    return (1336-52*j)*29-r,a,b,c

class Variant:
    def __init__(self,a,b,c):
        self.code = f'{a}{b}{c}'
        self.T = V.B.propagate({(10,37):100+a,(10,38):109+b,(10,39):117+c,
                                (11,47):168,(12,51):178,(12,58):261})
        self.t = t = self.T[12]
        self.term = {j:terminal(t,j) for j in range(1,13)}
        self.shift = self.term[1][0]-12
        self.f = f = [2*(i*i+t[65-i])-66*i for i in range(14)]
        self.F = F = [min(f[i]+f[w-i] for i in range(max(0,w-13),min(w,13)+1))
                      for w in range(27)]
        self.g = g = [0]+[F[w-1]-F[w] for w in range(1,27)]
        assert 38 == min(g[1:]) and g[1:] == sorted(g[1:],reverse=True)
        self.low = g[18]
        self.donor = 8*g[18]+5*76-F[18]
        self.bonus = 9*g[18]+4*76-F[17]
        assert 2*g[18] + (g[18]-38)//2 <= 126
        assert min(38*w-F[w] for w in range(8,27))-32*2*g[18]+5000 >= self.bonus
        self.diff = [t[66-i]-t[65-i] for i in range(14)]
        assert min(self.diff) >= 11
        assert all(14*(11-5-(9-i)//2)>=10*i for i in range(1,9))
        self.points = [58*i-THETA[i]+f[i] for i in range(14)]
        self.delta = 564-min(self.points)
        self.extra = self.points[13]-min(self.points)
        assert 0<=self.shift<=66*self.delta and self.extra>=0
        self.bip = 1002+4*(t[57]-250)

all_cases = [Variant(*v) for v in product(range(2),range(2),range(3))]
orig = all_cases[-1]
assert orig.code == '112' and orig.T == V.S.T
assert [x.code for x in all_cases if not x.delta] == ['112']

def change(src, old, new):
    assert src.count(old) == 1,old
    return src.replace(old,new)

def compile_table(path, exe):
    src = path.read_text()
    src = change(src,'constexpr int T[]={338,324,310,296,282,270,256,243,231,219,208,195,185};',
                 'int T[13]; int expected[13];')
    src = change(src,'int R[]={178,190,201,213,225,237,250,261};',
                 'for(int &x:T)assert(scanf("%d",&x)==1); '
                 'for(int j=1;j<=12;j++)assert(scanf("%d",&expected[j])==1); '
                 'int R[8]; for(int &x:R)assert(scanf("%d",&x)==1); ')
    src = change(src,'assert(r>0);','assert(r>0 && terminalLoss[j]==expected[j]);')
    if path.parent == L:
        src = change(src,'assert(terminalLoss[1]==12);',
                     'const int ceiling=678+terminalLoss[1]-12; assert(terminalLoss[1]>=12);')
        src = change(src,'terminalLoss[2]>678','terminalLoss[2]>ceiling')
        src = change(src,'assert(loss<=678);','assert(loss<=ceiling);')
    subprocess.run(['g++','-x','c++','-std=c++17','-O3','-DWEIGHTED','-','-o',str(exe)],
                   input=src.encode(),check=True)

def make_tables(tmp):
    for path,digest in [(A/'Floor.cpp','34f6d20af8a5911d72c54a6a481f5b581bc6c5b4c0e58da31713b5ff6a92b445'),
                        (L/'UpperFloor.cpp','a4b6a0075018ce5fc28d71e851b4bd71354789b411a879122c695224b00fcbe8')]:
        exe = tmp/path.stem
        compile_table(path,exe)
        cache = {}
        for v in reversed(all_cases):
            vec = [v.T[13][67-j] for j in range(13)] + [v.term[j][0] for j in range(1,13)]
            vec += [v.t[n] for n in range(51,59)]
            key = tuple(vec)
            if key not in cache:
                raw = subprocess.check_output([str(exe)],input=(' '.join(map(str,vec))+'\n').encode())
                if v is orig:
                    assert sha256(raw).hexdigest()==digest
                cache[key]=raw
            (tmp/(path.stem+v.code)).write_bytes(cache[key])
            print(path.stem,v.code,sha256(cache[key]).hexdigest(),flush=True)

def cut_index(t,e,d):
    assert 24<=t<=37 and 0<=e<=102 and e%2==0 and 0<=d<=185
    return ((t-24)*52+e//2)*186+d

def read_tables(tmp):
    for stem in ('Floor','UpperFloor'):
        ref = None
        for v in reversed(all_cases):
            raw = (tmp/(stem+v.code)).read_bytes()
            rows = [tuple(map(int,line.split(b','))) for line in raw.splitlines()[1:]]
            if v is orig:
                ref = [r for r in rows if r[1]%2==0]
                if stem=='Floor':
                    V.deletion_table = lambda rows=ref: rows
                else:
                    U.table = lambda rows=ref: rows
            selected = (r for r in rows if r[1]%2==0)
            delta = array("h",[-1])*(14*52*186)
            for x,y in zip(ref,selected,strict=True):
                assert x[:3]==y[:3] and x[3]<=y[3]
                index = cut_index(*x[:3])
                assert delta[index]==-1
                delta[index] = y[3]-x[3]
                if stem=='Floor' and x[1]<=20 and x[2]<=x[1]+7:
                    assert delta[index]==v.shift
            setattr(v,stem,delta)
            setattr(v,stem+'Hash',sha256(raw).hexdigest())

def load(p):
    return json.loads(p.read_text())

def plans():
    """name, shortcut, generator, prices, log, prefix, hi, case"""
    import AllHigh
    oldhigh = V.AllHigh
    V.AllHigh = AllHigh
    for H,slices in V.CASES.items():
        if H==32:
            continue
        for lo,hi in [(0,0)]+slices:
            name = f'H{H}'+(f'e{lo}' if lo else 'full')
            model = V.system(H,lo,hi) if lo else V.B.System(H,'excess')
            yield name,1,model,load(A/'prices'/(name+'.json')),A,name,hi,None
            del model
    for lo,hi in [(24,28),(29,36)]:
        name = 'H31e18t'+str(lo)
        yield name,1,V.system(31,18,18,lo,hi),load(A/'prices'/(name+'.json')),A,name,18,None
    for e,cap,upper,lower,bare in [(14,20,1366,1328,24),(16,19,1362,1330,20)]:
        for q,threshold in [('D',cap+1),('W',upper),('low',-lower),('bare',bare)]:
            name = f'H31e{e}{q}'
            yield name,0,V.objective(e,q,threshold,None if q=='D' else cap),load(A/'prices'/(name+'.json')),A,name,e,None
    for name,lo,hi,func in [('Small',24,25,P.small),('Large',26,31,P.large)]:
        yield name,0,func(P.model(lo,hi)),load(E/'prices'/(name+'.json')),E,name,16,None
    m = V.system(31,14,14,24,27)
    m.cols = [(v,s,c) for v,s,c in m.cols if v[0]!='cut' or v[3]<=20]
    yield 'Exterior14',0,P.exterior14(m),load(E/'prices'/'Exterior14.json'),E,'Exterior corollary',14,None
    del m
    for joint,name,prefix in [(False,'Prices14','H=31 e=14'),(True,'Prices32','Joint H=31')]:
        yield name,0,C.P.system(joint),load(B/(name+'.json')),B,prefix,16,None
    V.AllHigh = oldhigh
    for name,(_,hi) in U.CASES.items():
        yield 'U_'+name,1,U.system(name),load(L/'UpperPrices.json')[name],L,name,hi,None
    for name,m in C.Boundary.cases():
        yield name,1,m,load(L/(name+'.json')),L,name,20,None
        del m
    cases = load(L/'Cases.json')
    C.coverage(cases)
    for i,case in enumerate(cases,1):
        keep = int(i in (33,34,35) or 39<=i<=50)
        yield f'F_{i:02}',keep,C.system(case),load(L/'prices'/f'{i:02}.json'),L,f'{i:02}',20,case

@lru_cache(None)
def penalty(mode,hi,d,u,tup):
    t = dict(enumerate(tup,48))
    upper = mode.startswith('upper')
    scale = 6 if mode in ('simple','upperFirst') else 1
    if upper:
        e = hi-(0,8,14,18,22)[min(u,4)]
        last = 0 if e<14 else 1 if e<=34 else 2
    else:
        e = hi-(0,8,14,16)[min(u,3)]
        last = 1 if mode=='light' and e<=22 else max(0,1+(e-14)//8)
    orders = tuple(66-d-i for i in range(last+1))
    z = min(scale*(4*t[n]+16*i)+127*(i>0 and (mode=='simple' or mode=='upperFirst' and e<22))
            for i,n in enumerate(orders))
    return z,orders

for v in all_cases:
    v.tup = tuple(v.t[n] for n in range(48,61))

def log_check(model,prices,log,prefix):
    with redirect_stdout(StringIO()) as stream:
        result = model.verify(prices)
    lines = (log/'Replay.txt').read_text().splitlines()
    assert result<0 and any(line.startswith(prefix+' ') and line.endswith(' '+stream.getvalue().strip())
                            for line in lines), (prefix,stream.getvalue())
    return result

def evaluate(name,keep,m,prices,log,prefix,hi,case):
    """Recompute all changed coefficients in the priced residual and its family maxima."""
    baseline = log_check(m,prices,log,prefix)
    p = Counter({k:prices.get(str(k),0) for k in m.keys})
    rhs = m.rhs
    gap = -m.target*SCALE-sum(p[k]*x for k,x in rhs.items())
    isupper = name.startswith('U_')
    mode = ('upperFirst' if name=='U_first' else 'upper' if isupper else
            'simple' if name in ('H31e30','H31e32') else 'light' if name=='H31e38' else 'standard')
    highrow = 'first' if mode=='upperFirst' else 'allHigh'
    highmodel = highrow in m.keys
    used = set()
    n = 0
    if 'donor1' in rhs or 'donor' in rhs:
        row = 'donor1' if 'donor1' in rhs else 'donor'
        n = rhs[row]//760
        assert rhs[row]==760*n
    else:
        row = 'donor'
    weak = p['weak']
    bonus = p['bonus']
    donor = p[row]
    slack = case is not None and case[5]=='slack'
    if case:
        N,U0 = case[3:5]
        factor = 14*N*U0 if slack else 1
    cuts = SCALE
    if 'weighted' in rhs:
        cuts = p['weighted']
    elif 'wt' in rhs:
        cuts = p['wt']
    elif 'previousScore' in rhs:
        cuts = p['previousScore'] + (0 if case else SCALE)
    elif 'legacy' in rhs:
        cuts += p['legacy']
    gaps = [gap - (donor*n+weak)*(v.donor-760)-bonus*(v.bonus-684) for v in all_cases]
    errors = [Counter() for _ in all_cases]
    base_errors = Counter()
    correction = p['Bip']+p['More']+3*p['Boost']
    @lru_cache(None)
    def changes(d,b,r,a,f):
        w = d+b
        if b>=6 and highmodel:
            pen0,orders = penalty(mode,hi,d,r+a,orig.tup)
            used.update(orders)
        values = []
        for v in all_cases:
            delta = 0
            if b>=6 and highmodel:
                pen,_ = penalty(mode,hi,d,r+a,v.tup)
                delta += p[highrow]*(pen0-pen)
            if donor or weak or bonus:
                z = orig.F[w]-v.F[w]
                saving = (58+min(58,orig.g[w])-v.low-min(v.low,v.g[w])
                          if b>=6 and d-b in (2,3) else 0)
                delta += weak*z+(donor*n+bonus)*(z+saving)
            if f and b==5:
                delta += correction*(1002-v.bip)
            if slack:
                if b==13:
                    delta -= p['objective']*3*(v.extra-6)*14*U0*max(0,N-r)
                if not f and r and not a:
                    diff = min(v.diff[b:d+1])-min(orig.diff[b:d+1])
                    delta -= p['objective']*21*U0*4*diff*max(0,N-r)
            values.append(delta)
        return values

    @lru_cache(None)
    def edge(u):
        return [donor*(orig.F[u-2]-orig.F[u]-v.F[u-2]+v.F[u]) for v in all_cases]

    for col,s,c in m.cols:
        fam = col[0]
        z = SCALE*s+sum(p[k]*x for k,x in c.items())
        adj = None
        if fam=='cut':
            _,t,e,d,loss = col
            index = cut_index(t,e,d)
            assert (orig.UpperFloor if isupper else orig.Floor)[index]==0
            if case:
                adj = [3*(cuts*v.Floor[index]+p['objective']*factor*(66*v.delta if slack else v.shift))
                       for v in all_cases]
            else:
                adj = [3*cuts*(v.UpperFloor if isupper else v.Floor)[index] for v in all_cases]
        elif fam=='vertex' and hi:
            _,d,b,t,k,f,r,a = col
            adj = changes(d,b,r,a,f)
        elif fam=='bare' and donor:
            for x,y in (col[1:],col[1:][::-1]):
                if x[0]==5 and x[2]:
                    u = y[0]+(y[0] if y[3] else 13)
                    assert 2<=u<=26
                    adj = edge(u) if adj is None else [a+b for a,b in zip(adj,edge(u))]
        if adj is None:
            if z>base_errors[fam]:
                base_errors[fam]=z
        else:
            assert adj[-1]==0
            for err,x in zip(errors,adj):
                if z+x>err[fam]:
                    err[fam]=z+x
    usage = []
    if used:
        source = {'upper':'Upper32','upperFirst':'Upper32','simple':'All31Simple','light':'All31Light'}.get(
                  mode,'AllHigh32' if m.H==32 else 'AllHigh')
        for order in sorted(used):
            usage.append((12,order,orig.t[order],source+'.py/'+highrow,name,'conditional',keep,p[highrow]))
    if hi:
        usage.append((None,None,None,'UpperFloor.cpp' if isupper else 'Floor.cpp',name,
                      'weighted cut',keep,cuts))
    if donor or weak or bonus or 'donor' in rhs or 'bonus' in rhs:
        usage.append((None,None,None,'Check16.py/deficiency',name,'donor or bonus',keep,donor*n+weak+bonus))
    if 'Bip' in rhs:
        usage.append((12,57,250,'BipWidth.cpp/C[4]',name,'conditional',keep,correction))
    if case:
        usage.append((None,None,None,'Check33.py/'+case[5],name,'selection',keep,p['objective']))
    elif name in ('U_small','Prices14','Prices32','Large','Exterior14'):
        usage.append((None,None,None,'Order67Lower32/selection',name,'selection',keep,SCALE))
    results = []
    for v,err,gapv in zip(all_cases,errors,gaps):
        rounding = sum(LIMIT[k]*max(err[k],base_errors[k]) for k in LIMIT)
        results.append((v.code,name,keep,len(m.cols),gapv+rounding,gapv,rounding))
    assert results[-1][4]==baseline
    changes.cache_clear()
    edge.cache_clear()
    print(name,'000',results[0][4],'112',baseline,flush=True)
    return results,usage

def entries(usage):
    # C++ j=0 and all scalar T[j] tests are consistency checks only.
    for stem in ('Floor.cpp','UpperFloor.cpp'):
        for j in range(13):
            n = 67-j
            yield 13,n,orig.T[13][n],stem,'scalar-self-check','conditional',j,'',''
            for i in range(14):
                k = n-1-i
                tag = 'weighted+scalar-self-check' if j else 'scalar-self-check'
                yield 12,k,orig.t[k],stem,tag,'conditional',j,'',''
    # Reaching terminal j requires e >= 14 + 8(j-1). List the envelope,
    # even when further constraints can remove individual paths.
    top = {f'H{h}e{lo}':hi for h in (30,31) for lo,hi in V.CASES[h]}
    top.update({'U_'+name:hi for name,(_,hi) in U.CASES.items()})
    for cap,order,bound,source,name,tag,keep,weight in usage:
        if cap:
            yield cap,order,bound,source,name,tag,'',keep,weight
        elif tag=='weighted cut':
            for j in range(1,2+(top.get(name,20)-14)//8):
                for k in range(53-j,67-j):
                    yield 12,k,orig.t[k],source+'/weighted',name,'conditional',j,keep,weight
        else:
            # The deficiency and selection tests use all 14 degree positions.
            # The latter test one additional order in the slack variant.
            for k in range(52,67 if source=='Check33.py/slack' else 66):
                yield 12,k,orig.t[k],source,name,'conditional','',keep,weight

def emit(path, fields, rows):
    out = StringIO()
    writer = csv.writer(out,lineterminator='\n')
    writer.writerow(fields.split())
    writer.writerows(rows)
    data = out.getvalue().encode()
    if sys.argv[1:]==['--write']:
        (HERE/path).write_bytes(data)
    else:
        assert (HERE/path).read_bytes()==data,path

def finish(results,usage):
    results.sort(key=lambda r:r[0])
    for v in all_cases:
        rows = [r for r in results if r[0]==v.code]
        kept = [r for r in rows if r[2]]
        assert len(rows)==95 and len(kept)==47 and sum(r[3] for r in kept)==1864522
        print(v.code,'failures',sum(r[4]>=0 for r in kept),'of 47 retained,',
              sum(r[4]>=0 for r in rows),'of 95 total',flush=True)
        assert (next(r[4] for r in kept if r[1]=='H30e14')<0) == (v is orig)
    emit('Later.csv','variant consumer shortcut columns corrected gap rounding',results)
    emit('LaterInputs.csv','cap order bound source consumer status j shortcut weight',entries(usage))
    def series(xs):
        return ' '.join(map(str,xs))
    emit('LaterVariants.csv',
         'variant t12_51_58 f g1_26 F18 donor bonus bip points diff first_loss slopes_a_b_c losses Floor_sha256 UpperFloor_sha256',
         ((v.code,series(v.t[i] for i in range(51,59)),series(v.f),series(v.g[1:]),
           v.F[18],v.donor,v.bonus,v.bip,series(v.points),series(v.diff),v.term[1][0],
           '|'.join(series(u[1:]) for u in v.term.values()),series(u[0] for u in v.term.values()),
           v.FloorHash,v.UpperFloorHash) for v in all_cases))

def populations():
    """Test the degree and local neighbour-sum relaxation. No graph is asserted."""
    for v in all_cases[:-1]:
        # Multiplicity, root degree, number of neighbours of degrees 9,10,11.
        if v.code[:2]=='11':
            rows = [(18,9,4,4,1),(6,9,4,3,2),(30,10,3,5,2),
                    (6,11,2,6,3),(6,11,3,4,4)]
        else:
            rows = [(10,9,5,4,0),(4,9,6,3,0),(52,10,1,9,0)]
        assert sum(x[0] for x in rows)==66
        twice = sum(x[0]*x[1] for x in rows)
        assert twice%2==0 and twice//2>=v.T[13][66]
        for count,d,i,j,k in rows:
            assert d==i+j+k
            assert 9*i+10*j+11*k+v.t[65-d]<=twice//2
        for i in range(9,12):
            for j in range(9,12):
                edges = sum(x[0]*x[j-7] for x in rows if x[1]==i)
                assert edges==sum(x[0]*x[i-7] for x in rows if x[1]==j)
                assert i!=j or edges%2==0
        assert sum(x[0]*v.f[x[1]] for x in rows)<=0
        assert sum(x[0]*(58*x[1]-THETA[x[1]]) for x in rows)<66*564

def main():
    assert sys.argv[1:] in ([],['--write'])
    populations()
    C.P.arithmetic()
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        exe = tmp/'bip'
        subprocess.run(['g++','-std=c++17','-O3',str(L/'BipWidth.cpp'),'-o',str(exe)],check=True)
        raw = subprocess.check_output([str(exe)],text=True)
        assert '7 graphs, 1 score 994, 88 score 996' in raw
        make_tables(tmp)
        read_tables(tmp)
    results,usage = [],[]
    for args in plans():
        r,u = evaluate(*args)
        results.extend(r)
        usage.extend(u)
        del args
    finish(results,usage)

if __name__=='__main__':
    main()
