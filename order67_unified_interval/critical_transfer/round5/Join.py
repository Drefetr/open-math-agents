"""Transfer only to the six-key a=26 fibre of the pinned reduced catalogue."""
import csv
import gzip
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import sys

from Verify import baseline, here

if not __debug__:
    raise RuntimeError("Assertions required")
ROOT = here.parents[1] / "integration"


def save(out, name, columns, rows):
    with (out/name).open('w',newline='') as f:
        writer=csv.writer(f,lineterminator='\n')
        writer.writerow(columns.split())
        writer.writerows(rows)


def omissions(m,pop,allowed):
    # On a single labelled set of 26 vertices allow every potential edge.
    labels=[i for i,n in enumerate(pop) for _ in range(n)]
    edges=list(combinations([j for j,d in enumerate(labels) if d],2))
    common=None
    possible=set()
    for t in range(1,m-113):
        for mask in combinations(edges,t):
            q=list(pop)
            for v,delta in Counter(v for edge in mask for v in edge).items():
                d=labels[v]
                if d<delta:
                    break
                q[d]-=1
                q[d-delta]+=1
            else:
                if tuple(q) in allowed[m-t]:
                    possible.add(m-t)
                    common=set(mask) if common is None else common.intersection(mask)
    return int(common==set()), sorted(possible)


def union(out):
    allowed=defaultdict(set)
    with (here/'Populations.csv').open() as f:
        data=csv.reader(f)
        next(data)
        for row in data:
            m,h,*p=map(int,row[:7])
            if row[7]=="open":
                allowed[m].add(tuple(p))
    assert min(allowed)==114
    lines=[]
    totals=Counter()
    for m in range(112,117):
        h=2*m-208
        single=proper=0
        for pop in baseline(m):
            full=int(pop in allowed[m])
            other,sizes=omissions(m,pop,allowed)
            keep=int(bool(full or other))
            totals[h]+=keep
            single+=full
            proper+=other
            reason='retained' if keep else ('floor' if m<114 else 'no_cover')
            lines.append((m,h,*pop,full,other,' '.join(map(str,sizes)),keep,reason))
        print("Union",h,len(baseline(m)),single,proper,totals[h])
    save(out,'Union.csv','M_R E n8 n9 n10 n11 n12 single proper sizes_below keep reason',lines)
    assert {h for h in totals if not totals[h]}=={16,18}
    return totals


def reduced(out,totals):
    source=ROOT/'round4'
    data={}
    with gzip.open(source/'Reduced.csv.gz','rt') as f:
        reader=csv.reader(f)
        header=next(reader)
        assert header=='H a E D e j Xmin Xmax near'.split()
        for row in reader:
            H,a,E,D,e,j,lo,hi,near=(int(z,0) for z in row)
            if a!=26:
                continue
            key=(H,a,E,D,e,j)
            assert key not in data and 34<=H<=41 and 16<=E<=e<=32
            assert E%2==e%2==0 and j in [1,2] and lo<=hi
            if E<20:
                reason='floor'
            elif j>1:
                reason='spanning'
            else:
                reason='retained'
            refs={'floor':'Populations.csv','spanning':'Overlap.md','retained':''}
            data[key]=(*row,int(reason=='retained'),reason,refs[reason],totals.get(E,''))
    assert len(data)==6480 and sum(k[2]<26 for k in data)==4882
    save(out,'Records.csv',' '.join(header)+' keep reason certificate union_populations',data.values())
    groups=defaultdict(list)
    for k,r in data.items():
        groups[k[:3]].append((k,r))
    summary=[]
    with (source/'Groups4.csv').open() as f:
        for g in csv.DictReader(f):
            key=tuple(int(g[t]) for t in ('H','a','E'))
            if key[1]!=26:
                continue
            rows=groups.pop(key)
            states={k[3] for k,r in rows}
            after={k[3] for k,r in rows if r[9]}
            tally=Counter(r[10] for k,r in rows)
            assert (len(states),len(rows))==(int(g['states']),int(g['records']))
            summary.append((*key,len(states),len(after),len(rows),
                            tally['floor'],tally['spanning'],tally['retained']))
    assert not groups
    save(out,'Summary.csv','H a E states_in states_out records_in floor spanning records_out',summary)
    for H in [*range(34,42),0]:
        print("Reduced",H or 'all',*[sum(s[i] for s in summary if not H or s[0]==H)
                                      for i in range(3,9)])
    assert Counter(r[10] for r in data.values())=={'floor':2357,'spanning':1389,'retained':2734}
    return data


def signed(out,data):
    seen=set()
    ids=defaultdict(set)
    with gzip.open(ROOT/'round3/v3/Paired3.csv.gz','rt') as f:
        for row in csv.DictReader(f):
            t,i,H,a,E,D,e,R,F=(int(row[k]) for k in
                               'transport id H a E D e reverseH reverseD'.split())
            assert t not in seen
            seen.add(t)
            if a!=26:
                ids[i].add(t)
                continue
            for h,d in ((H,D),(R,F)):
                record=data[h,a,E,d,e,1]
                assert record[10]=='floor' and E in (16,18)
            assert not ids[i]
    # Classify every transport directly. No reconstruction from marginal X ranges.
    by_id=defaultdict(Counter)
    with gzip.open(ROOT/'round3/v3/Paired3.csv.gz','rt') as f:
        for r in csv.DictReader(f):
            i=int(r['id'])
            if int(r['a'])==26:
                assert not ids[i]
                by_id[i][int(r['E'])]+=1
    assert len(seen)==53860 and len(ids)==92 and len(by_id)==12
    lines=[(i,c[16],c[18],sum(c.values()),0,'floor') for i,c in sorted(by_id.items())]
    assert sum(r[3] for r in lines)==3140
    print('Paired routes',len(seen),sum(map(len,ids.values())),'origin IDs',len(ids),len(ids)-len(lines))
    save(out,'Origins26.csv','id E16 E18 routes_in routes_out reason',lines)


if __name__=='__main__':
    work=Path(sys.argv[1])
    signed(work,reduced(work,union(work)))
