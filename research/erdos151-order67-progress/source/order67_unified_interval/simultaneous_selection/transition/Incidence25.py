"""Split marked links toward inactive lows. Integer replay."""
import csv
import json
import io
import sys
from Order24 import Triple,V,T,HERE,compute,costs


def model():
    M = Triple.model(14,20,25,34,8,14,False)
    old,M.cols = M.cols,[]
    F,g = costs()
    M.rhs['bonus'] = 684
    for v,z,c in old:
        if v[0]=='vertex':
            _,d,b,t,k,f,r,a = v
            h = d-b
            p = b,t,f,int(h==0)
            i = int(b<6 and not f)
            l = b-t-r
            if l>9-i:
                continue
            if b==13:
                if b-t>4:
                    continue
                c['raw',p] = -198-2*(0,0,1,3,3)[b-t]
            charge = 58+min(58,g[d+b]) if b>=6 and h in (2,3) else 0
            c['bonus'] = -F[d+b]-charge
            if h:
                M.eq.add(('toI',p))
            gap = 4*(66-d)-V.B.contacts(13,67,d,b)
            for s in sorted({0,min(h-a,9-i-l)}):
                C = c.copy()
                if h:
                    C['toI',p] = -s
                C['allHigh'] -= 2*(13-d)*s
                C['ia'] = 2*r*(l+s)+a*s+i*(4*r+3*a+gap)
                C['ai2'] = 2*(l+int(l>0))*(r+a)+2*a*s+f*(4*l+2*s+gap*int(d<13))
                M.add(v+(s,),z,C)
            continue
        if v[0] in ('mark','bare'):
            if v[0]=='mark' and min(v[1][0],v[2][0])>=6:
                c['bonus'] = 126
            for p,q in (v[1:],v[1:][::-1]):
                if v[0]=='mark' and q[0]<6 and not q[2]:
                    c['toI',p] += 1
                if v[0]=='bare' and p[0]==13 and q[0]<6:
                    c['raw',p] -= (5-q[0])*(2 if p[1]==9 else int(p[1]>=11))
        M.add(v,z,c)
    keys = set(M.rhs)
    for _,_,c in M.cols:
        keys.update(c)
    M.keys = sorted(keys,key=lambda k:(k not in M.eq,str(k)))
    return M


def replay():
    with (HERE.parent/'Open33.csv').open(newline='') as stream:
        rows = {(int(r['a']),int(r['e']),int(r['D'])) for r in csv.DictReader(stream)
                if int(r['a'])>=25 and int(r['e'])<=20 and int(r['D'])-int(r['e'])>=8}
    cuts = compute(model(),json.loads((HERE/'Debt25.json').read_text()))
    keep = sorted((k,cuts[k]) for k in rows if cuts[k]<0)
    assert len(rows)==101 and len(keep)==45
    assert max(u for k,u in keep)==-917257508
    out = io.StringIO()
    table = csv.writer(out,lineterminator='\n')
    table.writerow(['a','e','D','upper_numerator','outcome'])
    for k in sorted(rows):
        table.writerow([*k,cuts[k],'excluded' if cuts[k]<0 else 'open'])
    path = HERE/'Incidence25.csv'
    if '--write' in sys.argv:
        path.write_text(out.getvalue())
    assert path.read_text()==out.getvalue()
    print('Debt25',len(rows),'tested',len(keep),'excluded',max(u for _,u in keep),flush=True)

if __name__=='__main__':
    replay()
