"""Bitwise reconstruction. Use Verify.py for a separate set calculation."""
import csv, gzip, io, sys
from pathlib import Path
from collections import Counter, defaultdict
from fractions import Fraction

if not __debug__:
    raise RuntimeError('Enable Python assertions')
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
OLD=HERE.parent/'round4'
KEY='H a E D e j'
HIST='E e D aa u m5 m6 m7'
SUP='H E e D aa u m'
RICH='Xmin Xmax near'
METRICS='states groups records record_X holes Xmin Xmax'

def index(path,key,fields):
    data={}
    op=gzip.open if path.suffix=='.gz' else open
    with op(path,'rt',newline='') as f:
        for r in csv.DictReader(f):
            k=tuple(int(r[n]) for n in key.split())
            v=tuple(int(r[n],0) for n in fields.split())
            assert k not in data,(path,k)
            data[k]=v if len(v)>1 else v[0]
    return data

def write(out,name,fields,rows):
    def emit(f):
        w=csv.writer(f,lineterminator='\n')
        w.writerow(fields.split())
        w.writerows(rows)
    if name.endswith('.gz'):
        with (out/name).open('wb') as f, gzip.GzipFile('', 'wb', fileobj=f, mtime=0) as z:
            with io.TextIOWrapper(z,encoding='ascii',newline='') as t:
                emit(t)
    else:
        with (out/name).open('w',newline='') as f:
            emit(f)

def lo(x):
    assert x>0
    return (x&-x).bit_length()-1

def hi(x):
    assert x>0
    return x.bit_length()-1

def bounds(x):
    return lo(x),hi(x),(x>>67)&16383

def totals(d):
    return (len({k[:4] for k in d}),len({k[:3] for k in d}),len(d),
            sum(x.bit_count() for x in d.values()),
            sum(x.bit_count()<hi(x)-lo(x)+1 for x in d.values()),
            min(map(lo,d.values()),default=''),max(map(hi,d.values()),default=''))

def select(d,pred):
    return {k:x for k,x in d.items() if pred(k)}

def project(data,group):
    union=defaultdict(int)
    for k,x in data.items():
        if x:
            union[group(k)] |= x
    return dict(union)

def record42(k):
    E,e,D,*_=k
    return 42,25,E,D,e,1

def record25(k):
    H,E,e,D,*_=k
    return H,25,E,D,e,1

def input_masks(out):
    wide=index(out/'Wide.csv.gz',KEY,'Xmask')
    assert len(wide)==34091 and all(k[1]>25 for k in wide)
    support=index(OLD/'Support25.csv.gz',SUP,'Xmask baseline retained')
    records=index(OLD/'Records25.csv',KEY,'Xmask baseline retained')
    old_hist=index(OLD/'Masks42.csv.gz',HIST,'input_Xmask baseline_Xmask retained_Xmask')
    for table in (support,records,old_hist):
        assert all(x>0 and 0<=z<=y<=x and not (y & ~x or z & ~y) for x,y,z in table.values())
    for i in range(3):
        projected=project({k:v[i] for k,v in support.items()},record25)
        assert projected=={k:v[i] for k,v in records.items() if v[i]}
    v3=index(HERE.parent/'round3/v3/Hist42.csv.gz',HIST,'Xmask')
    assert {k:v[0] for k,v in old_hist.items()}==v3
    hist={k:v[2] for k,v in old_hist.items() if v[2]}
    all42=project(hist,record42)
    assert all42=={record42(k):v for k,v in index(OLD/'Exact42.csv','E e D','Xmask').items()}
    full=wide | projected | all42
    assert len(full)==len(wide)+len(projected)+len(all42)
    assert {k:bounds(x) for k,x in full.items()}==index(OLD/'Reduced.csv.gz',KEY,RICH)
    assert totals(full)[:4]==(5939,365,35415,439285)
    return full,hist,v3


def exterior(hist,v3):
    hall=ROOT/'hall/edge110'
    orig=index(hall/'Survivors.csv',HIST,'Xmask')
    live=orig.copy()
    for name,j,expected in (
        ('four_bare/Cuts.csv',9,(387,10254)),
        ('pure/Cuts.csv',11,(372,9588)),
        ('three_bare/Projection.csv',10,(0,0))):
        seen=set()
        with (hall/'round4'/name).open() as f:
            r=csv.reader(f)
            assert next(r)[:8]==HIST.split()
            for row in r:
                k=tuple(map(int,row[:8]))
                assert k not in seen and int(row[8])==orig[k]
                y=int(row[j])
                assert y>=0 and not y & ~orig[k]
                seen.add(k)
                live[k]&=y
        assert seen==orig.keys() and len(seen)==588
        assert (sum(map(bool,live.values())),sum(x.bit_count() for x in live.values()))==expected
    assert all(k in orig and not m & ~orig[k] and not m & live[k]
               for k,m in hist.items() if k[1]==20)
    # Published Cuts uses v3 masks. Check even the rows already eliminated.
    cuts={}
    with (ROOT/'hall/edge109/Cuts.csv').open() as f:
        r=csv.reader(f)
        assert next(r)==(HIST+' input_Xmask retained_Xmask gap').split()
        for row in r:
            k=tuple(map(int,row[:8]))
            x,y=map(int,row[8:10])
            assert k not in cuts and v3[k]==x and 0<=y and not y & ~x
            assert y==(0 if Fraction(row[-1])>0 else x)
            cuts[k]=y
    assert len(cuts)==2782 and cuts.keys()=={k for k in v3 if k[:2]==(18,18)}
    before=select(hist,lambda k:k[:2]==(18,18))
    after={k:x & cuts[k] for k,x in before.items() if x & cuts[k]}
    def size(d):
        return len(d),sum(x.bit_count() for x in d.values()),len({k[2] for k in d})
    assert size(before)==(1451,34023,37) and size(after)==(1160,27052,37)
    assert Counter(k[3] for k in after)==dict(enumerate((55,184,59,614,247,1)))
    assert select(after,lambda k:k[3]>=5)=={(18,18,18,5,0,0,0,0):(1<<138)-(1<<85)}
    return cuts,after

def reason(k):
    H,a,E,D,e,j=k
    why=[]
    if a==25 and E<18:
        why.append('floor25')
    if H==42 and e==20:
        why.append('exclude110')
    return '+'.join(why) or 'keep'

def summary(out,stages):
    def lines():
        for name,data in stages.items():
            bins=defaultdict(dict)
            for k,x in sorted(data.items()):
                H,a=k[:2]
                for b in [('all','all'),(H,'all'),('all',a),(H,a)]:
                    bins[b][k]=x
            for (H,a),d in bins.items():
                yield name,H,a,*totals(d)
    write(out,'Counts.csv','stage H a '+METRICS,lines())

def assignments(out,old,data):
    tests=[
        ('H34',lambda k:k[0]==34),
        ('H41a25',lambda k:k[:2]==(41,25)),
        ('H41a26',lambda k:k[:2]==(41,26)),
        ('a26',lambda k:k[1]==26),
        ('must_span26',lambda k:k[1]==26 and k[2]<26),
        ('X77',lambda k:old[k]>>77 & 1),
        ('H42',lambda k:k[0]==42)]
    rows=[]
    for name,cond in tests:
        for stage,source in [('r4',old),('r5',data)]:
            selected=select(source,cond)
            if name=='X77':
                selected={k:1<<77 for k,x in selected.items() if x>>77&1}
            rows.append((name,stage,*totals(selected)))
    write(out,'Assignments.csv','slice stage '+METRICS,rows)
    assert [r[2:5] for r in rows[:2]]==[(253,29,772),(241,28,739)]
    assert [r[4] for r in rows[2:4]]==[195,91]
    assert rows[7][4]==6480 and rows[9][2:5]==(868,38,4882)
    assert rows[10][2:5]==rows[11][2:5]==(35,15,92)
    one=select(data,lambda k:k[:2]==(41,25))
    assert Counter((k[2],k[4]) for k in one)=={(18,18):33,(18,20):30,(20,20):28}
    assert all(k[0]+k[1]==67 and 34<=k[0]<=38 for k,x in data.items() if x>>77&1)
    write(out,'X77.csv',KEY+' Xmask',((*k,x) for k,x in sorted(data.items()) if x>>77&1))


def main(out):
    old,hist,v3=input_masks(out)
    cuts,after=exterior(hist,v3)
    floor=select(old,lambda k:'floor25' in reason(k))
    ex=select(old,lambda k:'exclude110' in reason(k))
    overlap=select(floor,lambda k:k in ex)
    assert totals(floor)[:3]==(227,9,674)
    assert len(ex)==78 and len(overlap)==26
    first=select(old,lambda k:k not in floor)
    keyed=select(first,lambda k:k not in ex)
    assert totals(keyed)[:3]==(5686,355,34689)
    assert all(k[0]!=42 or k[1:3]==(25,18) and k[4:]==(18,1) for k in keyed)
    h42=project(after,record42)
    assert h42.keys()=={k for k in keyed if k[0]==42}
    new=keyed | h42
    assert all(x>0 and not x & ~old[k] for k,x in new.items())
    assert sum(x!=old[k] for k,x in new.items())==8
    assert totals(new)[:5]==(5686,355,34689,422877,1672)
    stages={'r4':old,'floor25':first,'endpoint42':keyed,'r5':new}
    summary(out,stages)
    for stage,d in stages.items():
        print(stage,*totals(d))
    assignments(out,old,new)
    def decisions():
        for k,x in sorted(old.items()):
            y=new.get(k,0)
            yield *k,x,y,'exchange109' if 0<y<x else reason(k)
    write(out,'Records.csv.gz',KEY+' input_Xmask retained_Xmask reason',decisions())
    write(out,'Reduced.csv.gz',KEY+' '+RICH,((*k,*bounds(x)) for k,x in sorted(new.items())))
    def audit_hist():
        for k,x in sorted(hist.items()):
            y=after.get(k,0)
            assert not y & ~x
            why=reason(record42(k))
            if why=='keep':
                assert k in cuts
                why='exchange109' if y!=x else 'keep'
            yield *k,x,y,why
    write(out,'Masks42.csv.gz',HIST+' input_Xmask retained_Xmask reason',audit_hist())
    write(out,'D42.csv','D r4_Xmask retained_Xmask lost_X',
          ((k[3],old[k],m,(old[k]^m).bit_count()) for k,m in sorted(h42.items())))
    def impact():
        for label,d in [('floor25',floor),('exclude110',ex),('overlap',overlap),
                        ('key_union',floor|ex)]:
            surviving=select(old,lambda k:k not in d)
            yield label,len(d),sum(v.bit_count() for v in d.values()),*(a-b for a,b in zip(totals(old)[:2],totals(surviving)[:2]))
        yield 'exchange109_after_keys',0,totals(keyed)[3]-totals(new)[3],0,0
    write(out,'Effects.csv','restriction removed_records lost_record_X lost_states lost_groups',impact())

if __name__=='__main__':
    main(Path(sys.argv[1]))
