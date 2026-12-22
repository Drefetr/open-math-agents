"""Audit the nested projections and export disjoint, host-specific summaries."""
from collections import defaultdict, Counter

import sys
from Search import Path, BASE, TRANS, read, accepts, bounds, counts, Catalogue
from CrossingHall import cuts

save=Catalogue.save
pipe=Catalogue.pipe


def compare(name, old, new, prices):
    assert new.keys()<=old.keys()
    rescued=changed=raised=lowered=0
    for k,v in new.items():
        p=old[k]
        assert p.X<=v.X<=v.Xmax<=p.Xmax and v.near & ~p.near==0
        assert accepts(prices,v.a,v.e,v.u,v.aa,v.c)
        assert Catalogue.check(v)==v[-8:]
        changed+=p!=v
        raised+=p.X<v.X
        lowered+=p.Xmax>v.Xmax
        rescued+=not accepts(prices,p.a,p.e,p.u,p.aa,p.c)
    print(name,'removed',len(old)-len(new),'changed',changed,'old minimizer fails but key survives',
          rescued,'minimum rises',raised,'maximum falls',lowered)
    return name,len(old)-len(new),changed,rescued,raised,lowered


def audit(work):
    old={v[:6]:v for v in read(BASE/'Latest.csv.gz')}
    caps={25:28,26:32,27:38,28:42,29:48}
    cap={k:v for k,v in old.items() if v.e<=caps.get(v.a,999)}
    hall={v[:6]:v for v in read(work/'Hall.csv')}
    joint={v[:6]:v for v in read(work/'Joint.csv')}
    initial=list(bounds())
    allprices=initial+cuts()
    changes=[compare('Hall',cap,hall,initial),compare('Joint',hall,joint,allprices)]
    save(work,'Changes.csv','pass removed changed rescued higher_min lower_max',changes)
    summary=[]
    for label,rows in [('Latest',old),('cap',cap),('Hall',hall),('Joint',joint)]:
        def row(label,vs):
            return (label,*counts(vs),min(v.X for v in vs),max(v.Xmax for v in vs),
                    min(v.E for v in vs),max(v.E for v in vs),max(v.e for v in vs),
                    max(v.D for v in vs),min(v.X-v.E for v in vs),max(v.Xmax-v.E for v in vs))
        summary.append((label,*row('all',list(rows.values()))))
        print(*summary[-1])
        for h in range(34,43):
            vs=[v for v in rows.values() if v.H==h]
            if vs:
                summary.append((label,*row(h,vs)))
                if label=='Joint': print(*summary[-1])
    fields='states groups records Xmin Xmax Emin Emax emax Dmax min_X_minus_E max_X_minus_E'
    save(work,'Counts.csv','stage H '+fields,summary)
    groups=defaultdict(list)
    for v in joint.values():
        groups[v[:3]].append(v)
        if v.a==27 and v.e==38:
            assert v.H==40 and v.c==v.u==v.aa==0
        if v.a==25 and v.e==28:
            assert v.aa==0 and 780*v.u+63*v.c<=1188
    save(work,'Groups.csv','H a E '+fields,
         ((*k,*row('',vs)[1:]) for k,vs in sorted(groups.items())))
    near=[v for v in joint.values() if v.near>>(77-67)&1]
    print('X=77',counts(near),'H42 floors',{E:min(v.X for v in vs)
          for (H,a,E),vs in sorted(groups.items()) if H==42})
    lost=Counter('cap' if k not in cap else 'Hall' if k not in hall else 'Joint'
                 for k in old if k not in joint)
    print('Disjoint record removals',lost)
    save(work,'Eliminated.csv','H a E D e j first',
         ((*k,'cap' if k not in cap else 'Hall' if k not in hall else 'Joint')
          for k in old if k not in joint))
    return joint


def signed(work,reduced):
    origins={v.id:v for v in read(TRANS/'Original5.csv') if v.outcome=='open'}
    paired=list(read(work/'Signs.csv'))
    rejected=list(read(work/'Removed.csv'))
    source={tuple(v) for v in read(BASE/'Transport.csv.gz') if v.id in origins}
    assert len(paired)+len(rejected)==len(source)==135929
    assert {v[:18] for v in paired+rejected}==source
    del source
    by_origin=defaultdict(list)
    by_total=defaultdict(list)
    sides=defaultdict(list)
    tight=Counter()
    for p in paired:
        by_origin[p.id].append(p)
        assert p.z0mask and p.t0mask and p.minX<=p.Xlo<=p.Xhi and p.reverseMinX<=p.reverseLo<=p.reverseHi
        assert p.Xlo+p.reverseLo<=p.sumLo<=p.sumHi<=p.Xhi+p.reverseHi
        r=67-p.a-p.H
        s=67-p.a-p.reverseH
        by_total[r+s].append(p)
        for label,H,D,lo,hi in [
                ('minimum',p.H,p.D,p.Xlo,p.Xhi),
                ('reverse',p.reverseH,p.reverseD,p.reverseLo,p.reverseHi)]:
            k=H,p.a,p.E,D,p.e,1
            assert reduced[k].X<=lo<=hi<=reduced[k].Xmax
            assert 2*(lo-p.E)>=124+7*(67-p.a-H)
            for h in ('all',H):
                sides[label,h].append((k,p.id,lo,hi))
        if 2*(p.sumLo-2*p.E)==248+7*(r+s):
            tight[p.H,p.reverseH,p.a,p.E,p.support]+=1
    print('Origins',len(by_origin),'paired',len(paired),'both tight',dict(tight))
    print('Changed floors',sum(v.Xlo!=v.minX for v in paired),sum(v.reverseLo!=v.reverseMinX for v in paired))
    def strata():
        for (kind,h),vs in sides.items():
            keys={k for k,i,x,y in vs}
            out=(kind,h,len({i for k,i,x,y in vs}),*counts(keys),len(vs),
                 min(x for k,i,x,y in vs),max(y for k,i,x,y in vs),
                 min(x-k[2] for k,i,x,y in vs),max(y-k[2] for k,i,x,y in vs))
            if h=='all': print(*out)
            yield out
    save(work,'SignedCounts.csv','sign H origins states groups records pairs Xmin Xmax min_X_minus_E max_X_minus_E',strata())
    sums=[(s,len(vs),min(v.sumLo-2*v.E for v in vs),max(v.sumHi-2*v.E for v in vs))
          for s,vs in sorted(by_total.items())]
    print('Paired X sum minus 2E by total inactive count',sums)
    save(work,'Paired.csv','total_r pairs min_sum_minus_2E max_sum_minus_2E',sums)
    def parents():
        for i,o in origins.items():
            vs=by_origin[i]
            yield (i,o.a,o.e0,o.D0,o.X0_min,len(vs),pipe(v.E for v in vs),
                   pipe(v.c0 for v in vs),pipe(v.support for v in vs),
                   pipe(v.H for v in vs),pipe(v.reverseH for v in vs),
                   min((v.Xlo for v in vs),default=''),max((v.Xhi for v in vs),default=''),
                   min((v.reverseLo for v in vs),default=''),max((v.reverseHi for v in vs),default=''))
    save(work,'Origins.csv','id a e0 D0 X0_min pairs E c0 support H reverseH Xlo Xhi reverseLo reverseHi',parents())


if __name__=='__main__':
    folder=Path(sys.argv[1]).resolve()
    joint=audit(folder)
    signed(folder,joint)
