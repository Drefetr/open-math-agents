"""Import previously reviewed cuts. Discovery alone never removes a bit."""
import csv, hashlib, subprocess, sys
from pathlib import Path
from Baseline import (HERE, ROOT, OLD, HIST, SUP, KEY, index, write, totals, bounds,
                      record25, record42, project)
import Signed

PATHS = {1:'simultaneous_selection/round5', 2:'inactive_recurrence/round5',
         3:'hall/edge110/round5/one_inactive', 4:'critical_transfer/round5',
         5:'active_contacts/round5'}
# Add only after reviewing the proof, conditioning, all coverage and exact replay.
# A tuple contains the reviewed path revision, domain, CSV path and file SHA-256.
# This interface is for universal reduced conditions. A conditional sign or new
# latent variable requires a separate adapter at its actual assignment level.
ACCEPTED = {}
COLUMNS = {'record':KEY, 'support':SUP, 'histogram':HIST}

def revision(folder):
    if not folder.is_dir():
        return 'absent'
    r=subprocess.run(['git','log','-1','--format=%H','--','.'],cwd=folder,
                     capture_output=True,text=True)
    return r.stdout.strip() or 'unversioned'

def load_rule(agent,universe):
    folder=ROOT/PATHS[agent]
    rev,domain,filename,expected=ACCEPTED[agent]
    assert revision(folder)==rev and len(rev)==40
    path=folder/filename
    assert hashlib.sha256(path.read_bytes()).hexdigest()==expected
    accepted={}
    with path.open() as f:
        for row in csv.DictReader(f):
            k=tuple(int(row[t]) for t in COLUMNS[domain].split())
            x=int(row['input_Xmask'],0)
            y=int(row['retained_Xmask'],0)
            assert k not in accepted and x==universe[domain][k]>0
            assert y>=0 and not y & ~x and row['certificate'].strip()
            accepted[k]=y
    # Partial coverage is permitted. Every omitted assignment survives.
    return domain,accepted

def reduce_masks(source,rules):
    result={d:table.copy() for d,table in source.items()}
    for domain,changes in rules:
        for k,mask in changes.items():
            assert 0<=mask and not mask & ~source[domain][k]
            result[domain][k] &= mask
    masks=result['record']
    for domain,coarse in [('support',record25),('histogram',record42)]:
        merged=project(result[domain],coarse)
        for k in {coarse(r) for r in source[domain]}:
            masks[k] &= merged.get(k,0)
    return {k:x for k,x in masks.items() if x}

def tests():
    # Two disjoint partial deletions can kill a bit only in combination.
    k=(41,25,18,22,18,1)
    p=(41,18,18,22,3,1,0)
    q=(41,18,18,22,3,2,0)
    x,y=1<<83,1<<85
    src={'record':{k:x|y},'support':{p:x|y,q:x},'histogram':{}}
    a,b=('support',{p:y}),('support',{q:0})
    assert reduce_masks(src,[a])==reduce_masks(src,[b])=={k:x|y}
    assert reduce_masks(src,[a,b])=={k:y}
    assert not reduce_masks(src,[a,b,('record',{k:x})])
    for bad in [{p:1<<84},{q:-1},{():x}]:
        try:
            reduce_masks(src,[('support',bad)])
        except (AssertionError,KeyError):
            continue
        raise AssertionError('Invalid mask accepted')

def universe(out):
    records=index(out/'Records.csv.gz',KEY,'retained_Xmask')
    base={k:x for k,x in records.items() if x}
    support=index(OLD/'Support25.csv.gz',SUP,'retained')
    hist=index(out/'Masks42.csv.gz',HIST,'retained_Xmask')
    s={k:x for k,x in support.items() if x and record25(k) in base}
    h={k:x for k,x in hist.items() if x}
    assert project(s,record25)|project(h,record42)=={k:x for k,x in base.items() if k[1]==25}
    return dict(record=base,support=s,histogram=h)

def main(out):
    tests()
    src=universe(out)
    base=src['record']
    current=base
    labels={}
    effects=[]
    reasons=[]
    reserved=[]
    for i,p in PATHS.items():
        seen=revision(ROOT/p)
        state='pending' if seen=='absent' else 'quarantined'
        if i in ACCEPTED:
            try:
                labels[i]=load_rule(i,src)
                state='verified'
            except (KeyError,ValueError,AssertionError,OSError,csv.Error) as e:
                print('Quarantined',i,str(e))
                state='quarantined'
        print('Agent',i,seen,state)
        before=current
        alone=base
        if i in labels:
            alone=reduce_masks(src,[labels[i]])
            current=reduce_masks(src,labels.values())
            for k,x in before.items():
                if current.get(k,0)!=x:
                    reasons.append((*k,i,x,current.get(k,0),ACCEPTED[i][2]))
        def delta(a,b):
            return tuple(x-y for x,y in zip(totals(a)[:4],totals(b)[:4]))
        # Overlap is measured on common records and common pairs only.
        intersection=sum((base[k] & ~before.get(k,0) & ~alone.get(k,0)).bit_count() for k in base)
        effects.append((i,state,*delta(base,alone),*delta(before,current),*delta(base,current),
                        len((base.keys()-before.keys()) & (base.keys()-alone.keys())),intersection))
        reserved.append((i,p,seen,state))
    columns=' '.join(prefix+'_'+unit for prefix in ('alone','increment','cumulative')
                     for unit in ('states','groups','records','record_X'))
    write(out,'Intake.csv','agent path revision status',reserved)
    write(out,'Impact.csv','agent status '+columns+' overlap_records overlap_record_X',effects)
    write(out,'Changes.csv',KEY+' agent input_Xmask retained_Xmask certificate',reasons)
    write(out,'Live.csv.gz',KEY+' Xmask',((*k,x) for k,x in sorted(current.items())))
    if labels:
        # Apply approved universal cuts to both signs before recomputing sums.
        # Original-specific conditions are never read as reduced masks.
        red={k:bounds(x) for k,x in base.items()}
        masks={k:current.get(k,0) for k in base}
        pairs=list(Signed.rebuild(red,masks,Signed.losses(),*Signed.inputs(),updating=True))
        prev={v.transport:v for v in Signed.rows(out/'Paired.csv.gz')}
        for row in pairs:
            assert row[:11]==prev[row[0]][:11]
            assert all(not x & ~y for x,y in zip(row[-5:],prev[row[0]][-5:]))
        header=' '.join(next(iter(prev.values()))._fields)
        write(out,'LivePaired.csv.gz',header,pairs)
        print('Updated signed routes, IDs',len(pairs),len({v[1] for v in pairs}))
    print('Intake result',*totals(current))
    if any(s[-1]=='quarantined' for s in reserved):
        print('Unreviewed stream detected. Its claims are not in the projection.')

if __name__=='__main__':
    main(Path(sys.argv[1]))
