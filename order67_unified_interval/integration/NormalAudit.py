"""Recompute all 96 original-order-33 cut bounds without the Normal price evaluator."""
import json
import sys
from collections import defaultdict
from Pair33 import NEW, rows, save

sys.path.insert(0, str(NEW))
import Normal
import Triple


def origins(filename):
    return {int(v['id']): tuple(int(v[k]) for k in ('a','e0','D0'))
            for v in rows(NEW/filename) if v['outcome']=='open'}


def audit(write):
    old = origins('Original2.csv')
    new = origins('Original3.csv')
    assert len(old)==165 and len(new)==141
    assert new=={i:k for i,k in old.items() if k[0]<33}
    target = {k for k in old.values() if k[0]==33}
    assert len(target)==24 and all(0<=d-e<=7 for a,e,d in target)
    caps = {tuple(int(v[k]) for k in ('a','e','D')):int(v['W_cap'])
            for v in rows(NEW/'Layer.csv')}
    assert max(caps[k] for k in target)<=1378
    book = json.loads((NEW/'Normal.json').read_text())
    model = Normal.standard(Normal.roots(0,1378,33,33,16,22))
    scale = Triple.B.V.B.SCALE
    assert scale==10**8 and len(set(map(str,model.keys)))==len(model.keys)
    assert model.rhs['ub']==-1378
    bounds = {}
    report = []
    for t in (0,2,3,4):
        price = book[f'mn33_{t}']
        assert price.keys()<=set(map(str,model.keys))
        assert all(type(x)==int for x in price.values())
        assert all(price.get(str(k),0)>=0 for k in model.keys if k not in model.eq)
        def dot(row):
            return sum(price.get(str(k),0)*v for k,v in row.items())
        threshold = scale*model.target + dot(model.rhs)
        paid = defaultdict(int)
        cuts = {}
        for tag,z,c in model.cols:
            if tag[0]=='vertex':
                _,d,b,_,k,f,_,j,s = tag
                h = d-b
                if b>=6:
                    assert not f and 0<=s<=1
                    if h and (h<=4 or k>h-3):
                        assert j+s>=2
                    z -= 102*max(0,(0,0,0,0,2,2,3,4)[h-j]-t)
            if tag[0]=='cut':
                key = tag[1:4]
                value = (z-102*9*t)*scale + dot(c)
                cuts[key] = max(value,cuts.get(key,value))
            else:
                paid[tag[0]] = max(paid[tag[0]],scale*z+dot(c))
        reserve = sum(Triple.B.V.B.LIMIT[k]*v for k,v in paid.items())
        assert target==set(cuts)
        for key in sorted(target):
            upper = cuts[key] + reserve - threshold
            assert upper<0
            bounds[key] = max(upper,bounds.get(key,upper))
            report.append((t,*key,caps[key],len(model.cols),reserve,threshold,cuts[key],upper))
        print('starter',t,'largest corrected numerator',max(cuts.values())+reserve-threshold)
    assert len(report)==96
    for v in rows(NEW/'Original3.csv'):
        if int(v['id']) in old.keys()-new.keys():
            assert v['outcome']=='Normal' and int(v['numerator'])==bounds[old[int(v['id'])]]
    save('NormalAudit.csv','starter a e0 D0 cap columns correction threshold cut upper',report,write)


if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    audit('--write' in sys.argv)
