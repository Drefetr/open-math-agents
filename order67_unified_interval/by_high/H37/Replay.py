"""Exact H=37 replay. Run via bash replay.sh [--emit]."""
import csv
import gzip
import hashlib
import io
import sys
from collections import defaultdict
from pathlib import Path as Directory
import Contact, Join, Path, Stars, T11

if not __debug__:
    raise RuntimeError("Assertions required")
here=Directory(__file__).resolve().parent
sys.path.insert(0,str(here.parents[2]/'order67_lower'))
from Order67LowerFloors import improved
fields="H a E D e j Xmask Xmin Xmax near".split()
sha="306697cf17ff448cacfc17aded7ed00839643169dd35890c640f5e6d0bcdb0d6"


def bounds(x):
    assert x>0
    return ((x&-x).bit_length()-1,x.bit_length()-1,(x>>67)&16383)


def load37(file):
    hist={}
    with gzip.open(file,'rt') as f:
        rows=csv.reader(f)
        assert next(rows)==fields
        for row in rows:
            if row[0]!='37':continue
            *k,x,l,h,n=map(int,row)
            k=tuple(k)
            assert len(k)==6 and k not in hist and (l,h,n)==bounds(x)
            hist[k]=x
    return hist


def counts(h):
    keys=[k for k,v in h.items() if v]
    return (len({k[:4] for k in keys}),len({k[:3] for k in keys}),len(keys),
            sum(v.bit_count() for v in h.values()))


def intake():
    file=here/'Round17.csv.gz'
    assert hashlib.sha256(file.read_bytes()).hexdigest()==sha
    h=load37(file)
    original=load37(here.parents[1]/'integration/round5/update/Reduced.csv.gz')
    check={}
    for k,v in original.items():
        H,a,E,D,e,j=k
        s=a-27
        if j>s+1 or s<0:continue
        if j==s+1 and 4*a+E//2<125+8*s-s*s//3:continue
        check[k]=v
    assert check==h==Contact.read()
    assert counts(h)==(527,41,2768,20804)
    for H,a,E,D,e,j in h:
        assert 27<=a<=30 and E<=e<=D and E%2==e%2==0 and 1<=j<=a-26
    assert sum(k[-1]==4 for k in h)==2
    for s in range(4):
        for t in range(s+1):
            assert Path.incident(s,t,0)==8*s-s*(s-1)//2+t*(t-1)//2
            assert Path.incident(s,0,t)==Path.incident(s,t,0)
            for p in range(t+1):
                assert Path.incident(s,t,p)==Path.incident(s,t,0)
    floors=improved()[11]
    assert all(floors[min(n,58)]>=v for n,v in T11.T11.items())
    return h


def verify():
    h=intake()
    stages=[('Round17',*counts(h))]
    removed=[]
    cur=h.copy()

    def reduce(name,result):
        assert result.keys()==cur.keys()
        for k,y in result.items():
            assert type(y)==int and y>=0 and not y&~cur[k]
            if cur[k]!=y:removed.append((*k,cur[k]^y,name))
        cur.update(result)
        stages.append((name,*counts(cur)))
        print(*stages[-1],flush=True)

    reduce('LiveTriangle',{k:v if k[5]<4 else 0 for k,v in h.items()})
    reduce('Support',{k:v if Path.greedy(k) else 0 for k,v in cur.items()})
    fine=Join.fine(h)
    ts=defaultdict(list)
    for (a,e,D,c,m,S,T),v in fine.items():
        ts[a,e,D].append(((c,m,S,T),v))
    candidates={}
    for k,mask in cur.items():
        H,a,E,D,e,j=k
        for t,x in ts[a,e,D]:
            if x&mask:candidates[k,t]=x&mask

    def project(stage):
        proj=dict.fromkeys(h,0)
        for (k,t),v in candidates.items():proj[k]|=v
        reduce(stage,proj)

    project('Contact')
    for kt,v in list(candidates.items()):
        k,t=kt
        y=Path.score_filter(k,*t,v)
        if y:candidates[kt]=y
        else:del candidates[kt]
    project('Scores')
    # All q=27 witnesses span at a=27. Allow every Round 17 population
    # with M <= U, including M=125 in the 126-edge union.
    pop=here/'Populations27.csv'
    assert hashlib.sha256(pop.read_bytes()).hexdigest()=='cd20d1fae46118d4e1e0808f7a616aecf373d9e7d1eb5d339201e261ec38adb7'
    data=list(csv.reader(pop.open()))[1:]
    assert len(data)==57 and sum(int(row[0])==125 for row in data)==8
    for line in data:
        size,idx,*nums=map(int,line)
        assert size in (125,126) and sum(nums)==27 and nums[-1]==0
        assert sum(d*t for d,t in enumerate(nums,8))==2*size
        for k in h:
            if k[1]==27 and 108+k[2]//2>=size:assert not cur[k]
    for stage in ('Stars','Individual','Endpoint','T11','Split','Tight','Omit'):
        rows=Stars.prices(stage+'.json.gz')
        for kt,v in list(candidates.items()):
            k,t=kt
            if stage in ('T11','Split','Tight') and (k[1]<29 or k[2]>28):continue
            if stage=='Omit':
                c,m,S,T=t
                if k[1]!=30 or k[2]<22 or k[4]>28 or m>2:continue
                assert k[-1]==1 and Path.hit(30,k[2])==1
                assert 120+(k[4]+c+T)//2<=146
            y=Stars.passmask(k,*t,v,rows)
            assert y==Stars.passmask(k,*t,v,rows,audit=True)
            if y:candidates[kt]=y
            else:del candidates[kt]
        project(stage)
    def refine(k,c,m,S,T,mask):
        return mask&candidates.get((k,(c,m,S,T)),0)
    passed=Join.replay(cur,fine,refine)
    assert passed==Join.replay(cur,fine,refine,audit=True)
    reduce('Join',passed)
    for k,x in cur.items():
        if not x:continue
        H,a,E,D,e,j=k
        assert j==1 and a in (29,30)
        assert Path.possible(a,4*a+E//2,0,0)==[a]
    reduce('Transfer',{k:x if not x or 4*k[1]+k[2]//2>={29:128,30:131}[k[1]] else 0
                       for k,x in cur.items()})
    assert all(k[1]==30 for k,x in cur.items() if x)
    check_exterior(cur,candidates)
    import Closure
    transfer = {k:v for k,v in cur.items() if v}
    for name,after in Closure.finish(transfer):
        reduce(name,{k:after.get(k,0) for k in h})
    assert not any(cur.values())
    assert [row[-2:] for row in stages[-4:]]==[(9,50),(8,48),(1,11),(0,0)]
    return h,cur,removed,stages


def check_exterior(cur,candidates):
    # These are necessary choices, projecting the price tables onto the
    # final masks. Join may constrain individual choices further.
    pure,mixed={},{}
    for k,x in cur.items():
        if not x:continue
        H,a,E,D,e,j=k
        opts={t:v&x for (key,t),v in candidates.items() if key==k and v&x}
        if D-e<5:
            assert opts=={(0,0,0,0):x}
            pure[k]=x
        else:
            assert (E,D,e) in {(22,27,22),(22,28,22),(22,29,24),(24,29,24)}
            expected={(5,1,0,5):x}
            if D==28:expected[6,1,0,6]=1<<99
            assert opts==expected
            mixed[k]=x
    assert (len(pure),sum(x.bit_count() for x in pure.values()))==(19,143)
    assert (len(mixed),sum(x.bit_count() for x in mixed.values()))==(4,19)


def encode(rows):
    s=io.StringIO()
    csv.writer(s,lineterminator='\n').writerows(rows)
    return s.getvalue().encode()


def outputs(h,cur,removed,stages):
    out={}
    keep=[k for k in sorted(cur) if cur[k]]
    out['Residual.csv']=encode([fields]+[(*k,cur[k],*bounds(cur[k])) for k in keep])
    out['Removals.csv']=encode([fields[:6]+['removed_mask','certificate']]+sorted(removed))
    out['Counts.csv']=encode([('stage','states','groups','records','pairs')]+stages)
    groups=defaultdict(list)
    for k in keep:
        H,a,E,D,e,j=k
        groups[a,4*a+E//2,4*a+e//2,j].append(cur[k])
    out['Groups.csv']=encode([('a','U','I','j','records','pairs')]+
        [(*k,len(v),sum(x.bit_count() for x in v)) for k,v in sorted(groups.items())])
    return out


def audit_files(h):
    # Reassemble from the actual CSV files, independent of stage order.
    recovered=dict.fromkeys(h,0)
    by_reason=set()
    for name in ('Removals.csv','Residual.csv'):
        with (here/name).open() as f:
            for row in csv.DictReader(f):
                k=tuple(int(row[c]) for c in fields[:6])
                reason=row.get('certificate','kept')
                x=int(row.get('removed_mask',row.get('Xmask')))
                assert x>0 and not x&recovered[k] and (k,reason) not in by_reason
                recovered[k]|=x
                by_reason.add((k,reason))
                if reason=='kept':
                    bits=[i for i in range(x.bit_length()) if x>>i&1]
                    assert bits[0]==int(row['Xmin']) and bits[-1]==int(row['Xmax'])
                    assert [t for t in range(67,81) if t in bits]==[
                        67+i for i in range(14) if int(row['near'])>>i&1]
    assert h==recovered


if __name__=='__main__':
    assert sys.argv[1:] in ([],['--emit'])
    h,cur,removed,stages=verify()
    for name,data in outputs(h,cur,removed,stages).items():
        f=here/name
        if '--emit' in sys.argv:f.write_bytes(data)
        assert data==f.read_bytes(),name
    audit_files(h)
    print('All masks reconciled.')
