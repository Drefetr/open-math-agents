"""Original H=33 and a=25, e>=20. Integer replay."""
import csv
import json
from Order24 import Triple,V,T,HERE,compute,costs


def model(name,charge=0):
    width = name=='Width25'
    large = name=='Weight25'
    roots = name in ('Roots25','Six25')
    assert width+large+roots==1
    assert charge in (0,510) and (not charge or name in ('Width25','Roots25'))
    M = Triple.model(22,22,25,25,8,9,False) if large else Triple.model(20,24,25,25,0,7,True)
    old,M.cols = M.cols,[]
    groups = set()
    if width:
        M.rhs['wt'] = M.target
        M.target = 136000
    if large:
        F,g = costs()
        M.rhs.update(weak=684,bonus=684)
    for v,z,c in old:
        if v[0]=='cut':
            if v[3]>31:
                continue
            z -= charge
        if width:
            c['wt'],z = z,0
        if v[0]=='vertex':
            _,d,b,t,k,f,r,a = v
            h = d-b
            p = b,t,f,int(h==0)
            if b-t-r>9-int(b<6 and not f):
                continue
            if name=='Six25' and b>=6 and h-a==7:
                continue
            if b==13:
                if b-t>4:
                    continue
                c['raw',p] = -198-2*(0,0,1,3,3)[b-t]
            if b>=6 and r+a==1:
                c['allHigh'] -= 4*T[66-d]-min(4*T[66-d-j]+16*j for j in (0,1))
            if width:
                z = 100*(d+b)
            if large:
                c['weak'] = -F[d+b]
                cost = 58+min(58,g[d+b]) if b>=6 and h in (2,3) else 0
                c['bonus'] = -F[d+b]-cost
            if roots:
                c['slackH'] = 2*(13-d)*(t+h-a)*int(h>0)
                if b>=6:
                    groups.add(p)
                    floor = 4*T[66-d]
                    if not (r+a):
                        floor = min(floor,18+4*T[65-d])
                    U = 1364 if name=='Six25' else 1360
                    c['root',p] = U+min(2*(h*h//4),h*k)-floor
        if v[0] in ('mark','bare'):
            if large and v[0]=='mark' and min(v[1][0],v[2][0])>=6:
                c['bonus'] = 126
            for p,q in (v[1:],v[1:][::-1]):
                if v[0]=='bare' and p[0]==13 and q[0]<6:
                    c['raw',p] -= (5-q[0])*(2 if p[1]==9 else int(p[1]>=11))
                if roots and p[0]>=6:
                    c['root',p] -= 2*(q[0]+(q[0] if q[3] else 13))
        M.add(v,z,c)
    if roots:
        V.B.LIMIT['mix'] = 67*13*13
        for p in sorted(groups):
            M.add(('mix',p),0,{('root',p):1,'slackH':-1})
    keys = set(M.rhs)
    for _,_,c in M.cols:
        keys.update(c)
    M.keys = sorted(keys,key=lambda k:(k not in M.eq,str(k)))
    return M


def check(name,rows,charge=0,extra=0):
    M = model(name,charge)
    P = json.loads((HERE/(name+'.json')).read_text())
    cuts = compute(M,P)
    upper = max(cuts[k] for k in rows)-extra*100*V.B.SCALE
    print(name,'charge',charge,'cuts',len(rows),'upper',upper,flush=True)
    assert upper<0


def replay():
    with (HERE.parent/'Open33.csv').open(newline='') as stream:
        rows = {(25,int(r['e']),int(r['D'])) for r in csv.DictReader(stream)
                if int(r['a'])==25 and int(r['e'])>=20}
    assert len(rows)==26
    small = {k for k in rows if k[2]-k[1]<=7}
    # W<1366 in general, W<1362 if a high of exterior degree seven exists.
    check('Width25',small,extra=6)
    check('Width25',small,charge=510,extra=2)
    check('Six25',small)
    check('Roots25',small,charge=510)
    check('Weight25',rows-small)

if __name__=='__main__':
    replay()
