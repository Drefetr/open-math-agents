"""Integer replay at original H=33 and a=24."""
import csv
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'upper'))
import Triple
from Residual import compute

V = Triple.B.V
T = V.S.T[12]
if not __debug__:
    raise SystemExit("Enable assertions")


def costs():
    f = tuple(2*(j*j+T[65-j])-66*j for j in range(14))
    F = tuple(min(f[j]+f[w-j] for j in range(max(0,w-13),min(13,w)+1)) for w in range(27))
    g = (0,)+tuple(F[w-1]-F[w] for w in range(1,27))
    assert g[18]==58 and g[26]==38 and all(g[w]>=g[w+1] for w in range(1,26))
    assert 8*58+5*76-F[18]==760 and 9*58+4*76-F[17]==684
    return F,g


def model(name):
    roots,width,large = (name==x for x in ('Roots24','Width24','Weight24'))
    assert roots+width+large==1
    M = Triple.model(22,22,24,24,8,9,False) if large else Triple.model(20,24,24,24,0,7,True)
    old,M.cols = M.cols,[]
    groups = set()
    if width:
        M.rhs['wt'] = M.target
        M.target = 136000
    if large:
        F,g = costs()
        M.rhs.update(weak=684,bonus=684)
    for v,z,c in old:
        if width:
            c['wt'],z = z,0
        if v[0]=='vertex':
            _,d,b,t,k,f,r,a = v
            h = d-b
            p = b,t,f,int(h==0)
            if f and a+r>10 or b-t-r>10-int(b<6 and not f):
                continue
            if b==13:
                if b-t>4:
                    continue
                c['raw',p] = -198-2*(0,0,1,3,3)[b-t]
            if b>=6 and r+a==1:
                c['allHigh'] -= 4*T[66-d]-min(4*T[66-d-j]+16*j for j in (0,1))
            if width:
                z = 100*(d+b)
                c['tenupper'] = -int(f and a==10)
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
                        floor = min(floor,20+4*T[65-d])
                    c['root',p] = 1360+min(2*(h*h//4),h*k)-floor
        if v[0] in ('mark','bare'):
            if large and v[0]=='mark' and min(v[1][0],v[2][0])>=6:
                c['bonus'] = 126
            for p,q in (v[1:],v[1:][::-1]):
                if not roots and v[0]=='bare' and p[0]==13 and q[0]<6:
                    c['raw',p] -= (5-q[0])*(2 if p[1]==9 else int(p[1]>=11))
                if roots and p[0]>=6:
                    c['root',p] -= 2*(q[0]+(q[0] if q[3] else 13))
        if v[0]=='cut':
            if v[3]>31:
                continue
            if width:
                c['tenupper'] = {20:7,22:10,24:12}[v[2]]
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


def replay():
    with (HERE.parent/'Open33.csv').open(newline='') as stream:
        rows = {(24,int(r['e']),int(r['D'])) for r in csv.DictReader(stream) if int(r['a'])==24}
    assert len(rows)==26
    for name in ('Width24','Roots24','Weight24'):
        M = model(name)
        P = json.loads((HERE/(name+'.json')).read_text())
        cuts = compute(M,P)
        keys = {k for k in rows if (k[2]-k[1]>=8)==(name=='Weight24')}
        print(name,len(keys),'cuts',max(cuts[k] for k in keys),flush=True)
        assert all(cuts[k]<0 for k in keys)
        del M

if __name__=='__main__':
    replay()
