"""Exact clipping and starter certificates at a=25, e=16 or 18."""
import csv
import json
from Order24 import Triple,V,T,HERE,compute


def base(name,cap,U,seed):
    width = name=='EarlyWidth'
    roots = U>0
    simple = name=='EarlyThree'
    M = Triple.model(16,18,25,25,0,7,True)
    old,M.cols = M.cols,[]
    groups = set()
    if width:
        M.rhs['wt'] = M.target
        M.target = 136000
    for v,z,c in old:
        if v[0]=='cut':
            z -= seed
        if v[0]=='vertex':
            _,d,b,t,k,f,r,a = v
            h = d-b
            p = b,t,f,int(h==0)
            i = int(b<6 and not f)
            l = b-t-r
            j = h-a
            if l>9-i or (b>=6 and j>cap) or (f and a+r==13):
                continue
            if b==13:
                if b-t>4:
                    continue
                c['raw',p] = -198-2*(0,0,1,3,3)[b-t]
            if simple:
                M.add(v,z,c)
                continue
            z -= 102*int(b>=6 and j==7)
            if width:
                c['wt'],z = z,100*(d+b)
            if roots and b>=6:
                groups.add(p)
                floor = 4*T[66-d]
                if not (r+a):
                    floor = min(floor,18+4*T[65-d])
                c['root',p] = U+min(2*(h*h//4),h*k)-floor
            if h:
                M.eq.add(('toI',p))
            gap = 4*(66-d)-V.B.contacts(13,67,d,b)
            R = r+int(r>0)
            for s in sorted({0,min(j,9-l-i)}):
                C = c.copy()
                if h:
                    C['toI',p] = -s
                C['allHigh'] -= 2*(13-d)*s
                C['ia'] = 2*r*(l+s)+a*s+i*(4*r+3*a+gap)
                C['ai2'] = 2*(l+int(l>0))*(r+a)+2*a*s+f*(4*l+2*s+gap*int(d<13))
                C['ia2'] = 2*R*(l+s)+2*a*s+i*(4*r+2*a+gap*int(d<13))
                if roots:
                    C['slackH'] = 2*(13-d)*(t+j-s)*int(h>0)
                    need = max(0,2*(25-r-a)-gap*int(d<13)//2)+a
                    for q in (3,4,5):
                        C['mix',q] = (j-s)*(R+a)+t*max(0,R-q*(1-f))-int(b>=6 and h>0)*need
                M.add(v+(s,),z,C)
            continue
        if width:
            c['wt'],z = z,0
        if v[0] in ('mark','bare'):
            for p,y in (v[1:],v[1:][::-1]):
                if v[0]=='mark' and y[0]<6 and not y[2] and not simple:
                    c['toI',p] += 1
                if v[0]=='bare' and p[0]==13 and y[0]<6:
                    c['raw',p] -= (5-y[0])*(2 if p[1]==9 else int(p[1]>=11))
                if roots and p[0]>=6:
                    c['root',p] -= 2*(y[0]+(y[0] if y[3] else 13))
                    if v[0]=='bare' and not p[3] and not y[2]:
                        for q in (3,4,5):
                            c['mix',q] += min(q,y[0]-y[1]+int(y[0]>y[1]))
        M.add(v,z,c)
    if roots:
        V.B.LIMIT['mix'] = 67*13*13
        for p in sorted(groups):
            M.add(('mix',p),0,{('root',p):1,'slackH':-1})
    return M


def check(name,cap,U,seed,threshold,e):
    M = base(name,cap,U,seed)
    M.keys = list(set(M.rhs).union(*(set(c) for _,_,c in M.cols)))
    P = json.loads((HERE/(name+'.json')).read_text())
    cuts = compute(M,P)
    upper = max(cuts[25,e,d] for d in range(e,e+8))-threshold*100*V.B.SCALE
    print(name,cap,U,seed,e,upper,flush=True)
    assert upper<0


def replay():
    with (HERE.parent/'Open33.csv').open(newline='') as stream:
        rows = {(int(r['e']),int(r['D'])) for r in csv.DictReader(stream)
                if int(r['a'])==25 and int(r['e'])==18}
    with (HERE/'Incidence25.csv').open(newline='') as stream:
        removed = {(int(r['e']),int(r['D'])) for r in csv.DictReader(stream)
                   if int(r['a'])==25 and r['outcome']=='excluded'}
    assert rows-removed=={(18,d) for d in range(18,26)}
    check('EarlyThree',3,0,0,0,18)
    check('EarlyWidth',7,0,0,8,18)
    check('EarlySix',6,1366,204,0,18)
    check('EarlySeven',7,1366,408,0,18)

if __name__=='__main__':
    replay()
