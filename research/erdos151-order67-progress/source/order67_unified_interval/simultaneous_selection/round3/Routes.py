"""Rebuild the round-three transport intersection. See README.md."""
import csv
import gzip
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from io import StringIO
from pathlib import Path
import sys
from Zero import scores
from Joint import bits, outcomes
from Bare import possible
from Edits import reason

if not __debug__:
    raise RuntimeError("Enable assertions")
HERE = Path(__file__).resolve().parent
TR = HERE.parent/'transition'
INT = HERE.parents[1]/'integration'


def read(path):
    with (gzip.open if path.suffix=='.gz' else open)(path, 'rt', newline='') as src:
        yield from csv.DictReader(src)


def output(path, header, data):
    buf=StringIO()
    w=csv.writer(buf,lineterminator='\n')
    w.writerow(header.split())
    w.writerows(data)
    text=buf.getvalue().encode('ascii')
    path=HERE/path
    if '--write' in sys.argv:
        if path.suffix=='.gz':
            with path.open('wb') as fd, gzip.GzipFile(filename='',fileobj=fd,mode='wb',mtime=0) as f:
                f.write(text)
        else:
            path.write_bytes(text)
    found=path.read_bytes()
    if path.suffix=='.gz':
        found=gzip.decompress(found)
    assert found.replace(b'\r\n',b'\n')==text,path.name


def pick(row, fields):
    return tuple(int(row[k]) for k in fields.split())


def mask(values):
    return sum(1<<k for k in set(values))


@cache
def project(left,right,lo,hi):
    """Exact marginal masks and sum extrema on an integer sum interval."""
    lm=rm=totals=0
    for x in bits(left):
        if x<=hi:
            rest=right & ((2<<(hi-x))-(1<<max(0,lo-x)))
            if rest:
                lm|=1<<x
                rm|=rest
                totals|=rest<<x
    return lm,rm,next(bits(totals),-1),totals.bit_length()-1


def run():
    for line in (HERE/'Inputs.sha256').read_text().splitlines():
        digest,file=line.split()
        raw=(HERE/file).read_bytes()
        if file.endswith('.csv'):
            raw=raw.replace(b'\r\n',b'\n')
        assert sha256(raw).hexdigest()==digest,file
    parents={int(z['id']):z for z in read(TR/'Original5.csv') if z['outcome']=='open'}
    origin=list(read(TR.parent/'Open33.csv'))
    width={pick(z,'a e D'):int(z['W_cap']) for z in read(TR/'Layer.csv')}
    pre={pick(z,'H a E D e'):dict(tuple(map(int,p.split('/'))) for p in z['pairs'].split('|'))
         for z in read(TR/'Pre.csv') if z['j']=='1'}
    ranges={pick(z,'H a E D e'):pick(z,'Klo Khi') for z in read(TR/'Pre.csv') if z['j']=='1'}
    upper={pick(z,'H a E D e'):int(z['Xmax']) for z in read(INT/'Latest.csv.gz') if z['j']=='1'}
    three={int(z['id']) for z in read(HERE/'Three.csv') if z['outcome']=='excluded'}
    assert {389,390,*range(394,402),*range(403,408)} == three

    v1=INT/'round3/v1'
    signs=iter(read(v1/'Signs.csv.gz'))
    points=defaultdict(int)
    for row in read(v1/'Points.csv.gz'):
        H,a,E,D,e,j,u,t,b,m,lo,X=map(int,row.values())
        assert j==1
        points[H,a,E,D,e,D-e-u,m+67-a-H]|=X<<lo

    @cache
    def side(H,a,E,D,e,c,n,x):
        k=(H,a,E,D,e)
        hi=upper[k]
        X=mask(t for t,v in enumerate(scores(*k,c,n)) if x<=t<=hi and v>=0)
        assert X
        return X,pre[k][D-e-c]
    kept=[]
    removed=[]
    tight=[]
    parent=defaultdict(Counter)
    before=set()
    after=defaultdict(set)
    support={}
    sums=defaultdict(list)
    one=defaultdict(list)
    hist=Counter()
    tbits=Counter()
    for line,row in enumerate(read(INT/'Transport.csv.gz'),1):
        z=tuple(map(int,row.values()))
        i,H,a,E,D,e,c,c0,n,p,q,d,G,B,zlo,zhi,x,y=z
        if i not in parents:
            continue
        a0,e0,d0=pick(parents[i],'a e0 D0')
        assert (a,e0,d0)==pick(origin[i],'a e D') and a==a0
        r,s=67-a-H,67-a-G
        t=2*d0-(e0-e)-(c0-c)-d
        assert d==d0-2*p-q and d>=D and t>=B and D>=e+c and B>=e+c
        assert (n==0)==(c==0) and zlo<=zhi
        before.add((H,a,E,D))
        left,ml=side(H,a,E,D,e,c,n,x)
        right,mr=side(G,a,E,B,e,c,n,y)
        X,Y=next(bits(left)),next(bits(right))
        gaps=2*(x-E)-124-7*r,2*(y-E)-124-7*s
        assert min(gaps)>=0 and 2*(X-E)>124+7*r and 2*(Y-E)>124+7*s
        why=reason(e0,e,c0,c,n,p,q)
        if c0 in map(int,parents[i]['m0'].split('|')):
            v=tuple(map(int,next(signs).values()))
            assert v[:18]==z
            Z,T,XL,XU,YL,YU,SL,SU=v[18:]
        if c0 not in map(int,parents[i]['m0'].split('|')):
            assert a==32 and c0<4
            why='Pages'
        elif a==32:
            why='Pair'
        elif i in three:
            why='Three'
        elif a==31 and E==16:
            why='Stars'
        key=(H,a,E,D,e,c,n,G,B)
        base=(line,i,e0,d0,*key,c0,p,q,d,t)
        if not why:
            zmask=possible(a,e0,d0,c0,e,c,d,t,D,B,ranges[H,a,E,D,e],ranges[G,a,E,B,e],p,zlo,zhi)
            tbits['zbefore']+=zhi-zlo+1
            tbits['zafter']+=zmask.bit_count()
            zmask &= Z
            tbits['v1z']+=zmask.bit_count()
            if not zmask:
                why='Hall'
        if not why:
            left &= points[H,a,E,D,e,c,n] & ((2<<XU)-(1<<XL))
            right &= points[G,a,E,B,e,c,n] & ((2<<YU)-(1<<YL))
            left,right,oldsum,ceiling=project(left,right,SL,SU)
            assert left and right
            m0=int(origin[i]['defect_mask']) & T
            bound=width[a,e0,d0]
            candidates=outcomes(a,e,c,n,r,s,q,c0-c-q,d,t,bound,m0,ml,mr,2*next(bits(zmask))+(e0-e)//2)
            valid=tuple((flags,k) for flags,k in candidates if k<=ceiling)
            if not valid:
                why='joint-sum' if candidates else 'joint-width'
            else:
                limit=max(SL,min(k for flags,k in valid))
                left,right,minsum,maxsum=project(left,right,limit,ceiling)
                xlo=next(bits(left))
                ylo=next(bits(right))
                assert minsum>=limit
                tbits['joint-stronger']+=int(minsum>oldsum)
                tbits['joint-max-gain']=max(tbits['joint-max-gain'],minsum-oldsum)
                tbits['before']+=m0.bit_count()
                tbits['after']+=len({f[3] for f,k in valid})
                code=support.setdefault(valid,len(support))
                sums[r+s].append(minsum-2*E)
                one[r].append(xlo-E)
                one[s].append(ylo-E)
                after[H,a,E,D].add(i)
                kept.append((*base,hex(zmask),hex(ml),hex(mr),code,
                             hex(left),hex(right),xlo,ylo,minsum,maxsum))
        if why:
            removed.append((*base,why))
        if gaps==(0,0):
            tight.append((*base,x,y,X,Y,why or 'surplus'))
        parent[i][why or 'open']+=1
        hist[why or 'open']+=1
    assert next(signs,None) is None
    assert len(before)==187 and len(parents)==len(parent)==119 and sum(hist.values())==135929
    assert Counter(z[4] for z in tight)=={37:1,40:85}
    assert len(kept)+len(removed)==135929
    print('Attribution',hist,'defect bits',tbits)
    print('Surviving',sum(bool(z['open']) for z in parent.values()),len(after),len(kept))
    print('By r',sorted((k,min(v)) for k,v in one.items()))
    print('By s',sorted((k,len(v),min(v)) for k,v in sums.items()))
    print('Closed IDs',sorted(i for i,cnt in parent.items() if not cnt['open']))
    print('Support sets',len(support))
    head='transport id e0 D0 H a E D e c n reverseH reverseD c0 plusAA plusAO signedD reverseSignedD'
    output('Survivors.csv.gz',head+' z0mask prePlus preMinus supportID Xmask reverseXmask Xlo reverseXlo sumLo sumHi',kept)
    output('Eliminated.csv.gz',head+' reason',removed)
    output('Tight.csv',head+' oldX oldReverseX newX newReverseX outcome',tight)
    output('Supports.csv.gz','supportID oldMask plusMask minusMask t0 plusDefects minusDefects XsumFloor',
           ((code,*key[:4],hex(key[4]),hex(key[5]),L) for v,code in support.items() for key,L in v))
    output('Successors.csv','H a E D parentMask parents',
           ((*k,hex(mask(v)),len(v)) for k,v in sorted(after.items())))
    fields=sorted(hist.keys())
    output('Parents.csv','id a e0 D0 X0_min total '+' '.join(fields),
           ((i,*pick(parents[i],'a e0 D0 X0_min'),sum(z.values()),*(z[f] for f in fields))
            for i,z in sorted(parent.items())))


if __name__=='__main__':
    run()
