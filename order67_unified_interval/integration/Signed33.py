"""Price e in the reduced 33-high case with explicit marked crossings."""
import csv, json, sys
from pathlib import Path

if not __debug__:
    raise SystemExit("Enable assertions")

HERE = Path(__file__).resolve().parent
SEL = HERE.parent/'simultaneous_selection'
sys.path.insert(0, str(SEL/'upper'))
from Triple import model
from Residual import compute


def build(lo=24, hi=34, cap=22):
    M = model(14,cap,lo,hi,8,14,False)
    with (SEL/'Open33.csv').open() as stream:
        rows = {(int(r['a']),int(r['e']),int(r['D'])) for r in csv.DictReader(stream)}
    assert len(rows)==514
    old, M.cols = M.cols, []
    M.rhs['ourScore'] = M.target
    M.rhs['cross'] = 9
    M.target = 0
    for v,s,c in old:
        c['ourScore'] = s
        score = 0
        if v[0]=='cut':
            if v[1:4] not in rows:
                continue
            score = 1000*v[2]
        if v[0]=='vertex':
            _,d,b,t,k,f,r,a = v
            h = d-b
            if d<6 or h and (h<5 or k>h-3):
                continue
            if d==b==13:
                if b-t>4:
                    continue
                c['raw',(b,t,f,1)] = -198-2*(0,0,1,3,3)[b-t]
            if b-t-r>34-lo-int(b<6 and not f):
                continue
            c['cross'] = f*(h-a)
        M.add(v,score,c)
    M.keys = sorted(set(M.rhs).union(*(set(c) for _,_,c in M.cols)),key=lambda x:(x not in M.eq,str(x)))
    M.eq &= set(M.keys)
    M.start = len(M.cols)
    return M



def bounds():
    M = build()
    prices = json.loads((HERE/'Signed33.json').read_text())
    out = compute(M,prices)
    unit = 10**11
    price = prices['cross']
    assert price == 68464002385
    assert len(out) == 114 and len(prices)==966 and len(M.cols)==28912
    assert max(z for (a,e,d),z in out.items() if a<=32)==1956605183777 < 20*unit
    assert max(out.values())==2053592192247 < 20*unit + price
    cap = {k:9+(z-unit*k[1])//price for k,z in out.items()}
    assert all(z<9 for (a,e,d),z in cap.items() if a<=33 and e>=20)
    return cap


if __name__=='__main__':
    cap = bounds()
    print('Reduced H=33, 114 cuts with D-e>=8. At 9+ crossings e<=18 if a<=33.')
    print('At 10+ crossings e<=18 throughout. At 9+ crossings e<=20 throughout.')
    for a in range(24,35):
        print(a,[max([z for (b,e,d),z in cap.items() if b==a and e==v]+[-1]) for v in range(14,23,2)])
