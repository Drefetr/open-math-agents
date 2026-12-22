"""H=38 fixed-X replay. Run python3 -B Check.py or add --emit to write tables."""
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import csv
import gzip
import subprocess
import sys

if not __debug__:
    raise RuntimeError('Assertions are part of the proof')
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
BASE = HERE.parents[1]
R17 = BASE/'critical_transfer/round17'
OTHER = HERE.parent/'H39'
sys.path.insert(0, str(BASE/'integration/round5'))
import Wide
import Hall38
import Stop

HEADER = 'H,a,E,D,e,j,Xmask,Xmin,Xmax,near'
SRC = '306697cf17ff448cacfc17aded7ed00839643169dd35890c640f5e6d0bcdb0d6'
RAMSEY = (1,3,6,9,14,18,23,28)


def summary(d):
    return (len({k[:4] for k in d}), len({k[:3] for k in d}), len(d),
            sum(v.bit_count() for v in d.values()))


def fields(v):
    assert v > 0
    return v, (v & -v).bit_length()-1, v.bit_length()-1, (v >> 67) & 16383


def load():
    data = R17/'After.csv.gz'
    if not data.exists():
        data = OTHER/'Round17.csv.gz'
    assert sha256(data.read_bytes()).hexdigest() == SRC
    d = {}
    with gzip.open(data,'rt') as f:
        assert f.readline().strip() == HEADER
        for row in csv.reader(f):
            if row[0] == '38':
                k = tuple(map(int,row[:6]))
                assert k not in d and fields(int(row[6])) == tuple(map(int,row[6:]))
                d[k] = int(row[6])
    assert summary(d) == (508,30,2993,31072)
    assert Counter((k[1],k[5]) for k in d) == {
        (27,1):23,(28,1):943,(28,2):2,(29,1):1207,(29,2):812,(29,3):6}
    pop = OTHER/'Populations.csv'
    assert sha256(pop.read_bytes()).hexdigest()=='cd20d1fae46118d4e1e0808f7a616aecf373d9e7d1eb5d339201e261ec38adb7'
    with pop.open() as f:
        pops = [tuple(map(int,r)) for r in csv.reader(f) if r[0]=='125']
    assert [r[1] for r in pops] == [41,51,52,53,54,62,63,64]
    for M,idx,*p in pops:
        assert sum(p)==27 and sum((8+i)*n for i,n in enumerate(p))==2*M
        for _,a,E,D,e,j in d:
            if j==a-26 and j>=2:
                U,I=4*a+E//2,4*a+e//2
                if j==3:
                    assert U==I==140 and M+8*(j-1)>U
                else:
                    assert U==I==133 and U-8==M
    return d


def costs(a,b,raw):
    caps = [24+b,18+b-(b>=2),14+(b>=3)+max(0,b-4),
            12+max(0,b-3),9+(b>0)+max(0,b-4)]
    if raw and b==0:
        caps[2:4] = [13,10]
    return tuple(max(0,a-z) for z in caps)


def build(tmp, name):
    path = tmp/name
    subprocess.run(['g++','-O3','-std=c++17','-Wall','-Wextra',HERE/(name+'.cpp'),'-o',path],check=True)
    return path


def tables(tmp):
    programs = [build(tmp,name) for name in ('Weights','Audit')]
    @cache
    def test(n,f):
        assert f[1]>5 and f[4]>16
        args = list(map(str,(n,*f)))
        u,v = [list(map(int,subprocess.check_output([p,*args]).split())) for p in programs]
        assert u==v and len(u)==n+1
        return u
    rows = []
    for a in (28,29):
        n = 67-a
        for b in range(a-22):
            raw,weak = (test(39,costs(a,b,x))[:n+1] for x in (True,False))
            print('weighted',a,b,costs(a,b,True),raw[-1],weak[-1])
            rows.append((a,b,raw,weak[-1]))
    return rows


def specialise(src,rows):
    code = ['int price38[30][64][40]{}, weak38[30][64]{};',
            'void init38(){']
    for a,b,raw,weak in rows:
        for i,v in enumerate(raw):
            code.append(f'price38[{a}][{b}][{i}]={v};')
        code.append(f'weak38[{a}][{b}]={weak};')
    code += ['}', 'bool fits38(int a,int e,int b,int u,int c){',
             '  int K=5*a-e-u-2*b, alpha=0;',
             '  for(int n:{'+','.join(map(str,RAMSEY))+'})alpha+=(n<=c);',
             '  return K>=max(price38[a][b][67-a],weak38[a][b]+alpha);','}']
    def patch(old,new):
        nonlocal src
        assert src.count(old)==1,old
        src = src.replace(old,new)
    patch('bool hallOK(', '\n'.join(code)+'\nbool hallOK(')
    patch('loadHall(argv[10]', 'init38(); loadHall(argv[10]')
    patch('if(hallOK(a,e,b,u,c))','if(hallOK(a,e,b,u,c) && fits38(a,e,b,u,c))')
    patch('int floor=max(priced,5*a-D-2*b-rest);','''
                                if(5*a-D-2*b<price38[a][b][H-m])continue;
                                int floor=max({priced,5*a-D-2*b-rest,price38[a][b][P]});''')
    patch('if(!(allow>>b&1))continue;', """if(!(allow>>b&1))continue;
                                if(a==28 && b<=3){
                                    int K=140-e-u-2*b, n=m+1;
                                    bool ok28=false;
                                    for(int t=0;t<=K/4;t++){
                                        int L=(b==0?105+(t>=2):b==3?99+(t>=2):101+min(t,2));
                                        if(K>=L+max({0,c-4*n,c-3*n-t}))ok28=true;
                                    }
                                    if(!ok28)continue;
                                }
                                if(a==29 && b==1 && e>=42)continue;""")
    include = (HERE/'Stop.inc').read_text().replace('// TABLES38',Stop.generate())
    patch('bool search(Row',include+'\nbool search(Row')
    patch('actual=b;', '''if(!stop38(a,E,e,c,u,m,x,b,cnt))continue;
                                    actual=b;''')
    return src


def project(tmp,d,rows,hall):
    packed = gzip.decompress((Wide.HERE/'Wide.dat.gz').read_bytes())
    assert Wide.sha(packed)==Wide.CACHE
    parts = packed.split(b'\0')
    n = Wide.PARTS.index('next')
    parts[n] = b''.join(line for line in parts[n].splitlines(keepends=True)
                         if line.startswith(b'0 ') or tuple(map(int,line.split()[:6])) in d)
    original = Wide.prefix
    def scan():
        Wide.scan(tmp,b'\0'.join(parts))
        with (tmp/'raw').open() as f:
            out = {}
            for *key,bits in csv.reader(f):
                k = tuple(map(int,key))
                assert k not in out
                out[k] = int(bits,2)<<77
            assert out.keys()==d.keys()
            return out
    prior = scan()
    assert all(v & ~prior[k]==0 for k,v in d.items())
    assert Wide.PARTS[-1]=='prices.hall' and parts[-1].endswith(b'\n')
    for a,h in hall.items():
        parts[-1] += (' '.join(map(str,(a,*h,0)))+'\n').encode()
    Wide.prefix = lambda: specialise(original(),rows)
    try:
        after = scan()
        Stop.audit(tmp/"pts")
    finally:
        Wide.prefix = original
    assert all(v & ~prior[k]==0 for k,v in after.items())
    return after


def cut(k):
    _,a,E,D,e,j=k
    U=4*a+E//2
    assert E%2==e%2==0 and E<=e<=D
    if j==3:
        return 'ORDERED'
    if a==27 or (a==28 and j==2):
        return 'NO27'
    if a==28 and U<125:
        return 'FLOOR28'
    if a==29 and j==2 and U<133:
        return 'OVERLAP28'
    if a==29 and U<127:
        return 'FLOOR29'


def line(values):
    return ','.join(map(str,values))+'\n'


def write_or_check(name,txt,emit):
    target = HERE/name
    data = txt.encode('ascii')
    packed = name.endswith('.gz')
    if emit:
        target.write_bytes(gzip.compress(data,mtime=0) if packed else data)
    saved = target.read_bytes()
    assert (gzip.decompress(saved) if packed else saved)==data


def output(d,new,emit):
    removed = []
    live = {}
    groups = defaultdict(list)
    for k,mask in sorted(d.items()):
        reason = cut(k)
        v = 0 if reason else mask & new[k]
        if v!=mask:
            removed.append((*k,mask^v,reason or 'COVER38'))
        if v:
            live[k]=v
            _,a,E,D,e,j=k
            groups[a,4*a+E//2,4*a+e//2,j].append(v)
    check = live.copy()
    for *key,bits,reason in removed:
        k=tuple(key)
        assert bits>0 and not check.get(k,0)&bits
        check[k]=check.get(k,0)|bits
    assert check==d
    write_or_check('After.csv.gz',HEADER+'\n'+''.join(line((*k,*fields(v))) for k,v in live.items()),emit)
    write_or_check('Removed.csv.gz','H,a,E,D,e,j,removed_mask,lemma\n'+''.join(map(line,removed)),emit)
    out=['a,U,I,j,records,pairs,Xmask,Xmin,Xmax\n']
    for key,values in sorted(groups.items()):
        combined = 0
        for v in values:
            combined |= v
        out.append(line((*key,len(values),sum(v.bit_count() for v in values),*fields(combined)[:3])))
    write_or_check('Groups.csv',''.join(out),emit)
    print('before, after, groups(a,U,I,j)',summary(d),summary(live),len(groups))
    for a,j in [(28,1),(29,1),(29,2)]:
        t = {k:v for k,v in live.items() if k[1]==a and k[-1]==j}
        print('a,j,summary,first',a,j,summary(t),min(t),fields(t[min(t)]))
        for U in sorted({g[1] for g in groups if g[0]==a and g[-1]==j}):
            print(a,j,U,sorted(g[2] for g in groups if g[0]==a and g[1]==U and g[-1]==j))
    for reason in sorted({r[-1] for r in removed}):
        r = [v for v in removed if v[-1]==reason]
        print(reason,len(r),sum(tuple(t[:6]) not in live for t in r),sum(t[-2].bit_count() for t in r))
    return live


def main(emit):
    if (R17/'After.csv.gz').is_file():
        for script in ('Impact.py','Frontier.py'):
            subprocess.run([sys.executable,'-B',script],cwd=R17,check=True)
    else:
        print('Using the hash-identical public copy of the Round 17 output')
    subprocess.run([sys.executable,'-B',OTHER/'Weight28.py'],check=True)
    d=load()
    assert 145-42-2==105-4 and 2*38-13>5*13-5
    seeds = BASE/'critical_transfer/round3/Seeds.py'
    hall={a:Hall38.check(a) for a in (27,28,29)}
    assert hall=={27:(1200,2040,804,54,45180),28:(1240,2128,820,50,53240),
                  29:(1220,2008,812,10,58340)}
    assert (hall[27][-1]-34*hall[27][0])//hall[27][1]==2
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        subprocess.run([build(work,'Six')],check=True)
        needed={k:v for k,v in d.items() if not cut(k)}
        new=project(work,needed,tables(work),hall)
        subprocess.run([sys.executable,'-B',seeds,work/'seeds'],check=True)
        for script in ('Floor28.py','Floor29.py','Raise28.py'):
            subprocess.run([sys.executable,'-B',HERE/script,work/'seeds'],check=True)
    output(d,new,emit)
    subprocess.run([sys.executable,"-B",HERE/"Audit.py"],check=True)


if __name__=='__main__':
    assert sys.argv[1:] in ([],['--emit'])
    main(bool(sys.argv[1:]))
