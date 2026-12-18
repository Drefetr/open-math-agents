import csv, json, sys
from pathlib import Path
sys.path.insert(0,str(Path.cwd()))
from family import read33, screen, possible
def rows(name):
    with open('../active_contacts/'+name+'.csv') as f:
        for row in csv.DictReader(f):
            yield {k:int(v) for k,v in row.items()}
caps={(v['H'],v['a']):v for v in rows('joint')}
floors={(v['H'],v['a'],v['E']):v['X_min'] for v in rows('excess')}
roster=read33()
dest=open(sys.argv[2],"w")
groups={h:[] for h in range(33,44)}
with open(sys.argv[1]) as f:
    for line in f:
        z=json.loads(line)
        h,a,E,e,D=(z[k] for k in ('H','a','E','e','D'))
        c=caps[h,a]
        if h==34 and E>50: continue
        if E>c['E_max'] or e>c['e_max'] or D>c['D_max'] or D-E>c['Dextra_max']: continue
        if e-E>2*c['extraAA_max']: continue
        z['X'][0]=max(z['X'][0],c['X_min'],floors[h,a,E])
        z['P'][0]=max(z['P'][0],c['P_min'])
        for b in ('11','12','13'):
            k=b+('_max' if b=='13' else '_min')
            z['pure']['pop'+k]=(min if b=='13' else max)(c['P'+k],z['pure']['pop'+k])
        xs=screen(z,roster)
        if not xs: continue
        hi=max(x[2] for x in xs)
        if possible(z,hi):
            z["X"]=[min(x[1] for x in xs),hi]; z["screen"]=xs; print(json.dumps(z,separators=(",",":")),file=dest)
        groups[h].append((a,E,D,e,z['j'],min(x[1] for x in xs),hi,possible(z,hi)))
counts=[]
for h,v in groups.items():
    sizes=[len({t[:3] for t in v}),len({t[:2] for t in v}),len(v),len({t[:3] for t in v if t[-1]})]
    counts.append(sizes)
    print(h,*sizes,min(t[5] for t in v),max(t[6] for t in v),max(t[1] for t in v),max(t[2] for t in v))
print([sum(t) for t in zip(*counts)])
