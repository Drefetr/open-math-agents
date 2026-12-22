"""Independent residual summation on the three Omit column systems."""
import csv
import gzip
import json
import sys
from collections import defaultdict
from pathlib import Path
from Pair33 import BASE, NEW, save
sys.path.insert(0,str(NEW))
import Omit
import Triple

def audit(write):
    prices=json.loads((NEW/'Omit.json').read_text())
    result=[]
    scale=10**8
    assert Triple.B.V.B.SCALE==scale
    with gzip.open(BASE/'Residual.csv.gz','rt') as f:
        previous={int(v['D']) for v in csv.DictReader(f)
                  if (v['H'],v['a'],v['E'],v['e'])==('33','34','18','18')}
    assert set(range(18,24))<=previous
    for W in (1362,1366,1370):
        M=Omit.model(W)
        price=prices[str(W)]
        assert len({str(q) for q in M.keys})==len(M.keys)
        assert set(price)<={str(q) for q in M.keys}
        assert 'ub' in M.eq and M.rhs['ub']==-W
        assert all(type(v)==int for v in price.values())
        assert all(price.get(str(k),0)>=0 for k in M.keys if k not in M.eq)
        def dot(row):
            return sum(price.get(str(key),0)*n for key,n in row.items())
        threshold=M.target*scale+dot(M.rhs)
        costs=defaultdict(list)
        cuts=defaultdict(list)
        for tag,obj,row in M.cols:
            cost=scale*obj+dot(row)
            if tag[0]=='cut':
                assert tag[1:3]==(34,18)
                cuts[tag[3]].append(cost)
            else:
                costs[tag[0]].append(cost)
        assert set(cuts)==set(range(18,26))
        reserve=sum(Triple.B.V.B.LIMIT[family]*max(0,max(vals))
                    for family,vals in costs.items())
        for D in sorted(cuts):
            upper=max(cuts[D])+reserve-threshold
            assert upper<0
            result.append((W,D,len(M.cols),len(price),reserve,threshold,max(cuts[D]),upper))
        print(W,len(M.cols),'columns, maximum corrected numerator',
              max(z[-1] for z in result if z[0]==W))
    save('OmitAudit.csv','W D columns prices correction threshold cut upper',result,write)


if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    audit('--write' in sys.argv)
