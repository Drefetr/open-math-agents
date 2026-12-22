"""Partition every H=39 bit of the pinned Round 17 projection. Run under Python 3.11+."""
import csv,gzip,hashlib,io,sys
from collections import Counter,defaultdict
from functools import cache
from pathlib import Path
import Hall,Weight28,Prices,PriceAudit
if not __debug__:raise RuntimeError('Assertions required')
here=Path(__file__).resolve().parent
digest='306697cf17ff448cacfc17aded7ed00839643169dd35890c640f5e6d0bcdb0d6'
fields='H a E D e j Xmask Xmin Xmax near'.split()
previous_floor=124
floor28=127
def source():
    data=here/'Round17.csv.gz'
    assert hashlib.sha256(data.read_bytes()).hexdigest()==digest
    with gzip.open(data,'rt') as f:
        it=csv.reader(f)
        assert next(it)==fields
        return [tuple(map(int,r)) for r in it if r[0]=='39']

def stats(rows):
    return len({r[:4] for r in rows}),len({r[:3] for r in rows}),len(rows),sum(r[6].bit_count() for r in rows)
def ends(m):
    assert m
    return (m&-m).bit_length()-1,m.bit_length()-1,(m>>67)&16383
def values(m):
    while m:
        yield (m&-m).bit_length()-1
        m&=m-1

@cache
def refinements(e,D):
    # Every feasible B belongs to 0..(44-e)/2 by Hall.
    assert 18<=e<=42 and 0<=D-e<=34 and e%2==0
    legal=[]
    for u in range(D-e+1):
        c=D-e-u
        for n in range(0,1+c//3):
            if not Prices.populations(n,c):continue
            for B in range((44-e)//2+1):
                if not Hall.allows(e,B,u,c):continue
                K=140-e-2*B-u
                if not Weight28.allowed(K,B,c,n):continue
                if not Weight28.pair_bound(e,B,u):continue
                # All subsequent prices have J>=0. The smallest B dominates.
                legal.append((u,c,n,B))
                break
    return legal

@cache
def test(e,D,X):
    if not refinements(e,D):return 'H39-HW'
    for u,c,n,B in refinements(e,D):
        i=Prices.fail(e,u,c,n,X,B)
        if not i:return 'live'
        assert PriceAudit.verify(e,u,c,n,X,B,i)>0
    return 'H39-P'

def classify(r):
    H,a,E,D,e,j,m,*ext=r
    assert (H,a,j) in ((39,27,1),(39,28,1),(39,28,2))
    assert E%2==e%2==0 and E<=e<=D and tuple(ext)==ends(m)
    if a==27:return {'C27':m}
    if j==2:
        assert E==e==42
        return {'H39-E125':m}
    if 112+E//2<previous_floor:return {'H39-M':m}
    splits=Counter()
    for X in values(m):splits[test(e,D,X)]+=1<<X
    # Preserve every earlier certificate. Charge only previously live bits.
    U=112+E//2
    if U<floor28 and splits['live']:
        splits[f'H39-M{U}']=splits.pop('live')
    if splits['live']:
        I=112+e//2
        assert 127<=U<=I<=129
        splits[f'H39-Y{I}']=splits.pop('live')
    return splits

def render(name,header,rows):
    buf=io.StringIO()
    wr=csv.writer(buf,lineterminator='\n')
    wr.writerow(header)
    wr.writerows(rows)
    path=here/name
    if sys.argv[1:]==['--write']:path.write_bytes(buf.getvalue().encode())
    assert path.read_bytes()==buf.getvalue().encode()

def main():
    assert sys.argv[1:] in ([],['--write'])
    inp=source()
    assert stats(inp)==(333,15,1707,24439)
    assert len({r[:6] for r in inp})==len(inp)
    res=[];removed=[];checkpoint=[];after126=[]
    for r in inp:
        seen=0
        for label,m in classify(r).items():
            assert m>0 and not (m&seen)
            seen|=m
            if label.startswith('H39-Y'):
                after126.append((*r[:6],m,*ends(m)))
            if label in ('H39-M126','live') or label.startswith('H39-Y'):
                checkpoint.append((*r[:6],m,*ends(m)))
            if label=='live':res.append((*r[:6],m,*ends(m)))
            else:removed.append((*r[:6],m,label))
        assert seen==r[6]
    assert stats(checkpoint)==(64,4,142,1394)
    assert hashlib.sha256((here/'Through125.csv').read_bytes()).hexdigest()=='61ab5e33195567ef3d20b03f2320906415da971a8ddf0dfa0fd4aa4758fc0dbe'
    render('Through125.csv',fields,checkpoint)
    assert stats(after126)==(43,3,78,702) and not res
    render('Through126.csv',fields,after126)
    render('Residual.csv',fields,res)
    render('Removed.csv',fields[:6]+['removed_mask','certificate'],removed)
    groups=defaultdict(list)
    for r in res:
        h,a,E,D,e,j,*_=r
        groups[a,4*a+E//2,4*a+e//2,j].append(r)
    report=[(*k,len(v),sum(r[6].bit_count() for r in v),min(r[7] for r in v),max(r[8] for r in v))
            for k,v in sorted(groups.items())]
    render('Groups.csv','a U I j records pairs Xmin Xmax'.split(),report)
    print('Input',stats(inp),'residual',stats(res),'(a,U,I,j) groups',len(report))
    print('First key',min(res,default=None))
    for cert in sorted({r[-1] for r in removed}):
        print(cert,stats([r for r in removed if r[-1]==cert]))
    print('Partial reductions',len({r[:6] for r in res}&{r[:6] for r in removed}))
    print('Verified coverage of all incoming bits')
if __name__=='__main__':main()
