"""Regenerate the complete round-one input. See the ledger at 99c13359."""
import csv, json, sys
from family import read33, screen, possible, HERE

def rows(name):
    with (HERE.parent/'active_contacts'/(name+'.csv')).open() as f:
        for row in csv.DictReader(f):
            yield {k:int(v) for k,v in row.items()}

caps={(v['H'],v['a']):v for v in rows('joint')}
floors={(v['H'],v['a'],v['E']):v['X_min'] for v in rows('excess')}

def harvest(source, target):
    roster=read33()
    groups=set()
    states=set()
    pred=set()
    nr=0
    with open(source) as f, open(target,'w',newline='') as out:
        w=csv.writer(out,lineterminator='\n')
        w.writerow('H a E D e j W Q x X p P B C N nmask debt slack K0 K1 prior'.split())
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
            from33=int(possible(z,hi))
            key=h,a,E,D
            states.add(key)
            groups.add(key[:3])
            if from33: pred.add(key)
            nr+=1
            w.writerow([*key,e,z['j'],z['Wmin'],z['Qmin'],min(x[1] for x in xs),hi,
                *z['P'],z['pure']['pop11_min'],z['pure']['pop12_min'],z['pure']['pop13_max'],
                sum(1<<x[0] for x in xs),z['defect_mask'],z['slack_mask'],*z['K_range'],from33])
    counts=len(states),len(groups),nr,len(pred)
    print('Round one',counts)
    assert counts==(17415,692,147876,3978)

if __name__=='__main__':
    harvest(*sys.argv[1:])
