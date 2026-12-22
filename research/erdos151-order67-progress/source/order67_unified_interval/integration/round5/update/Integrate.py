"""Frozen five-stream join. Bit X always denotes the actual X."""
import sys, csv, gzip
from pathlib import Path
from collections import defaultdict,Counter
HERE=Path(__file__).resolve().parent
B=HERE.parent
sys.path.insert(0,str(B))
from Baseline import ROOT, KEY, index, totals, write, bounds, project
from Signed import rows, bits
A1=ROOT/'simultaneous_selection/round5'
A2=ROOT/'inactive_recurrence/round5'
A3=ROOT/'hall/edge110/round5/one_inactive'
A4=ROOT/'critical_transfer/round5'
A5=ROOT/'active_contacts/round5'
LABELS=['A1','A2','A3','A4','A5','A1+A4','placements35','contacts','common35']
METRICS='states groups records record_X'
def base_masks():
    b={k:x for k,x in index(B/'Records.csv.gz',KEY,'retained_Xmask').items() if x}
    assert totals(b)==(5686,355,34689,422877,1672,77,139)
    return b

def read_rules(base):
    rule={label:{} for label in LABELS}
    ref=defaultdict(dict)
    for label,name,n in [('A1',A1/'GreedyCuts.csv',9841),('A2',A2/'Records.csv',2920),
                         ('A3',A3/'Intake.csv',408),('A5',A5/'Intake.csv',6549),
                         ('A1+A4',A1/'Greedy26.csv',2709)]:
        for row in rows(name):
            k=row[:6]
            a,b=row.input_Xmask,row.retained_Xmask
            assert a==base[k] and b>=0 and not b&~a
            assert k not in rule[label] and row.certificate
            rule[label][k]=b
            if a!=b:ref[k][label]=row.certificate
        assert len(rule[label])==n
    assert set(rule['A2'])=={k for k in base if k[0]<=35}
    assert set(rule['A3'])=={k for k in base if k[1]==25 and k[4]>18}
    assert not rule['A1'].keys()&rule['A1+A4'].keys()
    for row in rows(A4/'Records.csv'):
        k=row[:6]
        assert k not in rule['A4'] and k[1]==26 and bounds(base[k])==row[6:9]
        assert row.keep==int(k[2]>=20 and k[5]==1)
        rule['A4'][k]=base[k]*row.keep
        if not row.keep:ref[k]['A4']=row.certificate
    assert set(rule['A4'])=={k for k in base if k[1]==26}
    return rule,ref

def fine(out,base,rule,ref):
    before,after=dict(),dict()
    for r in rows(out/'Refinements.csv.gz'):
        k=r[:6]
        q=k+(r.c,r.m)
        a,b,z=r[-3:]
        assert 0<=z and not (z&~b or b&~a or a&~base[k])
        assert r.c+r.u==r.D-r.e
        if int(r.S)==-1:
            assert q not in before and a==base[k]
            before[q]=(b,z)
        else:
            assert r.H==35 and r.S>=0
            x,y,w=after.get(q,(0,0,0))
            after[q]=(x|a,y|b,w|z)
    keys={k for k in base if k[1]>=26 and k[3]-k[4]<=11 and 67-k[0]-k[1]<=2}
    assert project({q:t[0] for q,t in before.items()},lambda q:q[:6])=={k:base[k] for k in keys}
    assert project({q:t[0] for q,t in after.items()},lambda q:q[:6])=={k:v for k,v in rule['A2'].items() if v}
    # All H35 placements already bind u,m,S,f,g,h,AI,AM,II,IM,MM.
    # At small cuts also demand the same (c,m) pass the A5 test.
    for label,source,domain,pos in [('placements35',after,{k for k in base if k[0]==35},1),
                                    ('contacts',before,keys,1),('common35',after,{k for k in base if k[0]==35},2)]:
        proj=project({q:t[pos] for q,t in source.items()},lambda q:q[:6])
        rule[label]={k:proj.get(k,0) for k in domain}
        for k,v in rule[label].items():
            limit=base[k]
            if label!='contacts':limit&=rule['A2'][k]
            if label!='placements35':limit&=rule['A5'].get(k,limit)
            assert not v&~limit
            if v!=limit:ref[k][label]='Refinements.csv.gz'
    for q,(a,b,z) in after.items():
        if q[:6] in keys:
            y,w=before.get(q,(0,0))
            assert b&~y==0 and z==b&w
    return before,after

def intersect(base,rule):
    return {k:x&rule.get(k,x) for k,x in base.items() if x&rule.get(k,x)}

def delta(a,b):
    return tuple(x-y for x,y in zip(totals(a)[:4],totals(b)[:4]))

def impacts(out,b,d):
    v=b
    stats=[]
    steps={'baseline':b}
    for label,table in d.items():
        alone=intersect(b,table)
        nxt=intersect(v,table)
        overlap=len((b.keys()-v.keys())&(b.keys()-alone.keys()))
        shared=sum((x&~v.get(k,0)&~alone.get(k,0)).bit_count() for k,x in b.items())
        synergy=len((v.keys()&alone.keys())-nxt.keys())
        assert len(b)-len(nxt)==len(b)-len(v)+len(b)-len(alone)-overlap+synergy
        stats.append((label,*delta(b,alone),*delta(v,nxt),*delta(b,nxt),overlap,shared,synergy))
        v=nxt
        steps[label]=v
        print(label,totals(v))
    header=' '.join(p+'_'+u for p in ('alone','increment','cumulative') for u in METRICS.split())
    write(out,'Effects.csv','test '+header+' overlap_records overlap_bits complementary_records',stats)
    return steps

def parents(out):
    old=index(A1/'Original34.csv','H0 a e0','inputD0 retainedD0')
    data=[]
    for row in rows(A1/'Parents34.csv'):
        k=row[:3]
        x,y=old.pop(k)
        assert k[0]==34 and y==row.inputD0 and not y&~x
        z=row.retainedD0
        assert z>=0 and not z&~y
        live=0 if k[1]==26 and k[2]<20 else z
        assert not z or live==z or (k==(34,26,18) and z==(1<<46)-(1<<18))
        data.append((*k,x,y,z,live,row.certificate,'A4' if z!=live else 'keep'))
    assert not old and [sum(t[i].bit_count() for t in data) for i in range(3,7)]==[18761,1880,1588,1560]
    write(out,'Original34.csv','H0 a e0 inputD0 hostD0 floorD0 retainedD0 reason1 reason4',data)

def summarize(out,stages):
    data=[]
    for label,v in stages.items():
        parts=defaultdict(dict)
        for k,x in v.items():
            for p in [('all','all'),(k[0],'all'),('all',k[1]),k[:2]]:
                parts[p][k]=x
        for H,a in [('all','all')]+[(H,'all') for H in range(34,43)]+[('all',a) for a in range(25,34)]+[
                (H,a) for H in range(34,43) for a in range(25,68-H)]:
            data.append((label,H,a,*totals(parts[H,a])))
    write(out,'Counts.csv','stage H a '+METRICS+' gapped_masks Xmin Xmax',data)

def main(out):
    b=base_masks()
    d,ref=read_rules(b)
    fine(out,b,d,ref)
    stages=impacts(out,b,d)
    coarse=stages['A1+A4']
    current=stages['common35']
    assert totals(coarse)[:4]==(3907,248,19738,224988)
    assert totals(current)==(3881,242,19671,224415,776,80,139)
    assert {k for k,x in current.items() if x>>80&1}=={(37,27,30,43,30,2)}
    assert {k for k in current if k[1]==25 and k[2:5:2]!=(18,18)}==set()
    assert all(k[1]!=26 or k[2]>=20 and k[5]==1 for k in current)
    assert all(k[0]!=34 for k in current)
    assert {k:x for k,x in current.items() if k[0]==42}=={k:x for k,x in b.items() if k[0]==42}
    data=[]
    for k,x in sorted(b.items()):
        reason='|'.join(t+'/'+p for t,p in ref[k].items()) or 'keep'
        assert (reason=='keep')==(current.get(k,0)==x)
        data.append((*k,x,*(d[t].get(k,x) for t in LABELS),coarse.get(k,0),current.get(k,0),reason))
    names=' '.join(t.replace('+','_')+'_mask' for t in LABELS)
    write(out,'Decisions.csv.gz',KEY+' input_Xmask '+names+' coarse_Xmask retained_Xmask certificates',data)
    write(out,'Reduced.csv.gz',KEY+' Xmask Xmin Xmax near',((*k,x,*bounds(x)) for k,x in sorted(current.items())))
    summarize(out,{'baseline':b,'coarse':coarse,'current':current})
    parents(out)
    print('missing interior values',sum(bounds(v)[1]-bounds(v)[0]+1-v.bit_count() for v in current.values()))
    print('first key',min(current),list(bits(current[min(current)])))

if __name__=='__main__':
    main(Path(sys.argv[1]))
