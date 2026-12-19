"""Exact reduced H38 exclusion. No optimisation package needed."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import csv, gzip, json, sys, subprocess
import Witness, Host, Scalar

if not __debug__:
    raise SystemExit("Enable assertions")
here = Path(__file__).resolve().parent
base = here.parent
header = 'H,a,E,D,e,j,Xmask,Xmin,Xmax,near'
removed = 'H,a,E,D,e,j,removed_mask,lemma'
scale = 10**13
mass = 20000


def read(path,digest=None):
    data = path.read_bytes()
    if digest:
        assert sha256(data).hexdigest()==digest
    return gzip.decompress(data).decode() if path.suffix=='.gz' else data.decode()


def report(name,head,rows,emit):
    data = head+'\n'+''.join(','.join(map(str,row))+'\n' for row in rows)
    path = here/name
    if emit:
        if name.endswith('.gz'):
            path.write_bytes(gzip.compress(data.encode(),mtime=0))
        else:
            path.write_text(data,newline='\n')
    assert read(path)==data


def counts(d):
    return len({k[:4] for k in d}),len({k[:3] for k in d}),len(d),sum(x.bit_count() for x in d.values())


def records(path,digest=None):
    data = iter(csv.reader(read(path,digest).splitlines()))
    assert next(data)==header.split(',')
    out = {}
    for row in data:
        if row[0]!='38':
            continue
        k = tuple(map(int,row[:6]))
        x,lo,hi,near = map(int,row[6:])
        assert k not in out and x>0
        assert ((x&-x).bit_length()-1,x.bit_length()-1,(x>>67)&16383)==(lo,hi,near)
        out[k] = x
    return out


def ledger():
    path = base.parents[1]/'critical_transfer/round17/After.csv.gz'
    if not path.exists():
        path = base.parent/'H39/Round17.csv.gz'
    live = records(path,'306697cf17ff448cacfc17aded7ed00839643169dd35890c640f5e6d0bcdb0d6')
    assert counts(live)==(508,30,2993,31072)
    print('Round 17',counts(live))
    for stage,target in [(base,(216,15,714,6100)),(base/'active28',(152,10,574,5319)),
                         (base/'overlap',(30,4,55,619)),(here,(0,0,0,0))]:
        data = iter(csv.reader(read(stage/'Removed.csv.gz').splitlines()))
        assert next(data)==removed.split(',')
        for row in data:
            k = tuple(map(int,row[:6]))
            mask = int(row[6])
            assert len(row)==8 and row[7] and mask>0 and (live[k]&mask)==mask
            live[k] ^= mask
            if not live[k]:
                del live[k]
        assert live==records(stage/'After.csv.gz') and counts(live)==target
        print(stage.name,counts(live))


def freeze(k):
    return tuple(map(freeze,k)) if isinstance(k,list) else k


def price(pts,cards,trace):
    e,_,_,m,*_ = pts[0]
    U = max(p[-1] for p in pts)
    V = max(522-D-(D-e-c)+26*m-T for e,D,x,m,c,T,W in pts)
    current = 14+8*m
    for B,nxt,entries in cards:
        assert type(B)==type(nxt)==int and 0<=current==B
        w = {freeze(k):x for k,x in entries}
        assert len(w)==len(entries) and all(type(x)==int for x in w.values())
        cols = Host.columns(m,U,V,B)
        eq = next(cols)
        assert all(k in eq or x<=0 for k,x in w.items())
        keys = eq.copy()
        dot = lambda f: sum(v*w.get(k,0) for k,v in f.items())
        low = size = 0
        for tag,f in cols:
            assert all(type(x)==int for x in f.values())
            keys.update(f)
            low = min(low,dot(f)+scale*f.get('B',0))
            size += 1
        assert w.keys()<=keys
        check = Scalar.audit(m,U,V,B,w,scale)
        assert low==check,(low,check)
        vals = []
        for pt in pts:
            e,D,x,m,c,T,W = pt
            direct = 29*w['A']+m*w['M']+(38-m)*w['Y']-2*B*w.get('B',0)
            r = dict(e=c+e,x=x,D=D,T=T,u=D-e-c,ext=T+c+e)
            direct += sum(w.get(k,0)*v for k,v in r.items())
            assert direct==dot(Host.rhs(pt,B))
            vals.append(direct)
        upper = max(vals)-mass*low
        assert upper//(2*scale)==nxt<B
        trace.append((e,m,U,V,len(pts),B,size,low,upper,nxt))
        print('price',trace[-1],flush=True)
        current = nxt
    assert current<0


def host(emit):
    data = records(base/'overlap/After.csv.gz',
                   '226f7ab1e66640117e98f7674c33530102aaff71bbadbeb2d8b6c5d9be80298e')
    assert counts(data)==(30,4,55,619)
    assert data[38,29,24,24,24,1]==(1<<114)-(1<<91)
    points = iter(csv.reader(read(base/'overlap/Placements.csv.gz',
                   '6f02b185a293b81327f8293dc25e47a88e4dbce69cc66ba052711bc3b3fbfc75').splitlines()))
    assert next(points)=='e D X m c T Wcap'.split()
    pts = [tuple(map(int,row)) for row in points]
    assert len(set(pts))==len(pts)==479
    keys = {(e,D,x) for (H,a,E,D,e,j),mask in data.items()
            for x in range(mask.bit_length()) if mask>>x&1}
    assert keys=={p[:3] for p in pts}
    for e,D,x,m,c,T,W in pts:
        cap = 1206-D-(D-e-c)+8*m-T+2*x
        assert D>=e+c and W==cap-(cap-e-c-T)%4
    assert counts({k:v for k,v in data.items() if k[2]>=28})==(7,2,9,83)
    assert all(p[3:6]==(0,0,0) for p in pts if p[:2]==(24,24))
    large = [p for p in pts if p[0]>=28]
    assert [p[:6] for p in large if p[3]]==[(28,33,101,1,5,5)]
    classes = Counter((p[0],p[3]) for p in large)
    assert classes=={(28,0):46,(28,1):1,(30,0):18}
    certs = json.loads(read(here/'Prices.json.gz'))
    assert [(e,m) for e,m,cards in certs]==sorted(classes)
    trace = []
    for e,m,cards in certs:
        price([p for p in large if p[0]==e and p[3]==m],cards,trace)
    report('Bounds.csv','e,m,Wcap,Vcap,placements,B,columns,minimum,adjusted_upper,next_B',trace,emit)
    cuts = []
    totals = Counter()
    for key,mask in sorted(data.items()):
        H,a,E,D,e,j = key
        assert H==38 and a==29 and j==1 and E%2==e%2==0 and 24<=E<=e<=30
        reason = 'LINK'+str(116+E//2) if E<=26 else 'HOST'+str(e)
        cuts.append((*key,mask,reason))
        totals[reason] += mask.bit_count()
    assert totals=={'LINK128':359,'LINK129':177,'HOST28':47,'HOST30':36}
    print('removals',totals)
    report('Removed.csv.gz',removed,cuts,emit)
    report('After.csv.gz',header,[],emit)
    report('Groups.csv','a,U,I,j,records,pairs,Xmask,Xmin,Xmax',[],emit)
    ledger()


def replay():
    emit = '--emit' in sys.argv
    if emit:
        sys.argv.remove('--emit')
    assert len(sys.argv) in (1,2)
    with TemporaryDirectory() as tmp:
        cache = Witness.Step126.inputs(Path(tmp))
        subprocess.run([sys.executable,'-B',here/'Path128.py'],check=True)
        Witness.replay(cache,Path(tmp))
        values = {8:[],9:[]}
        for line in (cache/'seeds').read_text().splitlines():
            d,*row = map(int,line.split())
            values[d].append(row[d].bit_count()+row[d+2].bit_count())
        assert [(len(v),min(v)) for v in values.values()]==[(393,4),(6198,1)]
    host(emit)


if __name__=='__main__':
    replay()
