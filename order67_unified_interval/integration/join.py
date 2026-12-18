"""Join the combined JSON lines with the inactive projection. Stream the result."""
from collections import defaultdict
import csv
from functools import cache
import hashlib
import json
from pathlib import Path
import sys

from original import fixed33

SOURCE=Path(__file__).resolve().parents[1]/'inactive_recurrence'/'profiles.csv'
raw=SOURCE.read_text()
assert hashlib.sha256(raw.encode()).hexdigest()=='8f875ab8c51008625bcce7f5744d27e181a4e656bc2563d0d94b5608337ff459'
tables=[{},{}]
for values in list(csv.reader(raw.splitlines()))[1:]:
    z,H,r,a,e,d,defects,slacks,k0,k1=map(int,values)
    assert H+r+a==67 and e%2==0 and e<=d
    assert (H,a,e,d) not in tables[z] and min(defects,slacks)>0
    tables[z][H,a,e,d]=defects,slacks,k0,k1
assert list(map(len,tables))==[19429,19325]
original={k:x for k,x in fixed33().items() if (33,*k) in tables[0]}


@cache
def prior(a,e,d):
    # Return non-dominated boxes for a possible original H=33 predecessor.
    boxes=set()
    for (t,e0,d0),x in original.items():
        if t==a and e0>=e and d0>=d:
            f,s,_,_=tables[0][33,t,e0,d0]
            m=d0-e0-((s & -s).bit_length()-1)
            boxes.add((m,f.bit_length()-1,x))
    return sorted((m,f,x) for m,f,x in boxes if not any(
        n>=m and g>=f and y<=x and (n,g,y)!=(m,f,x) for n,g,y in boxes))


def refine(row):
    assert row['branch']=='noncolourable' and row['scope']=='reduced'
    assert 'contacts' in row['switches'] and not row['from33']
    H,a,E,e,D,j=(row[i] for i in ('H','a','E','e','D','j'))
    t=tables[1].get((H,a,e,D))
    if not t:
        return
    f,s,k0,k1=t
    row.update(defect_mask=f,slack_mask=s,K_range=[k0,k1])
    # jDefect=Delta-r cannot increase, nor can the marked cut m.
    # For each surviving slack u retain the union of defect masks from boxes.
    transfer={}
    for m0,f0,x0 in prior(a,e,D):
        if x0>row['X'][1]:
            continue
        mask=f & ((2<<f0)-1)
        if not mask:
            continue
        for u in range(max(0,D-e-m0),s.bit_length()):
            if s>>u&1:
                transfer[u]=transfer.get(u,0)|mask
    row['from33_possible']=transfer
    return H,a,E,D,e,j


def main(input_file,envelope,output=None):
    summary=defaultdict(list)
    states=defaultdict(set)
    projected=defaultdict(set)
    reachable=defaultdict(set)
    count=defaultdict(int)
    incoming=0
    stream=Path(output).open('w') if output else None
    with Path(input_file).open() as source:
        for line in source:
            incoming+=1
            row=json.loads(line)
            key=refine(row)
            if key is None:
                continue
            H,a,E,D,e,j=key
            states[H].add((a,E,D))
            projected[H].add((a,e,D))
            count[H]+=1
            if row['from33_possible']:
                reachable[H].add((a,E,D))
            summary[H,a,E].append((D,e,j,*row['X'],*row['P'],row['pure']['pop11_min']))
            if stream:
                print(json.dumps(row,separators=(',',':')),file=stream)
    if stream:
        stream.close()
    assert incoming==273916
    print('Original 33 triples after intersection',len(original))
    print('H states induced_triples records states_from33')
    for H in range(33,44):
        print(H,len(states[H]),len(projected[H]),count[H],len(reachable[H]))
    print('Totals',sum(map(len,states.values())),sum(map(len,projected.values())),
          sum(count.values()),sum(map(len,reachable.values())))
    with Path(envelope).open('w',newline='') as f:
        writer=csv.writer(f,lineterminator='\n')
        writer.writerow('H a r E T D_low D_high induced_excess deletions X_low X_high P_low P_high eleven_low records'.split())
        for (H,a,E),group in sorted(summary.items()):
            assert len(group)==len(set(v[:3] for v in group))
            d,e,j,x,y,p,q,b=zip(*group)
            def show(vals):
                return '/'.join(map(str,sorted(set(vals))))
            writer.writerow([H,a,67-H-a,E,a+E,min(d),max(d),show(e),show(j),min(x),max(y),
                             min(p),max(q),min(b),len(group)])


if __name__=='__main__':
    main(*sys.argv[1:])
