"""Keep each signed cut residual, including those passing a global price."""
from collections import Counter
import csv
import io
import json
import sys
from Triple import HERE,model,B,terminal

def compute(M,P):
    S=B.V.B.SCALE
    assert set(P)<=set(map(str,M.keys))
    prices={k:P.get(str(k),0) for k in M.keys}
    assert all(type(x)==int and (x>=0 or k in M.eq) for k,x in prices.items())
    fixed=-M.target*S-sum(prices[k]*v for k,v in M.rhs.items())
    errors=Counter()
    cuts={}
    for v,s,c in M.cols:
        assert type(s)==int and all(type(x)==int for x in c.values())
        z=S*s+sum(prices[k]*x for k,x in c.items())
        if v[0]=='cut':
            cuts[v[1:4]]=z
        else:
            errors[v[0]]=max(errors[v[0]],z)
    fixed+=sum(B.V.B.LIMIT[k]*x for k,x in errors.items())
    return {k:fixed+z for k,z in cuts.items()}

def run():
    assert [terminal(j) for j in (1,2,3)]==[12,63,56]
    best={}
    for e,cap in [(22,18),(24,15)]:
        for q in [0,8]:
            name=('Triple' if not q else 'Boundary')+str(e)
            M=model(14,e,24,34,q,cap if q else 7,not q)
            P=json.loads((HERE/(name+'.json')).read_text())
            result=compute(M,P)
            print(name,len(result),max(result.values()),flush=True)
            for k,z in result.items():
                best[k]=min(best.get(k,(z,name)),(z,name))
    out=io.StringIO()
    w=csv.writer(out,lineterminator='\n')
    w.writerow(['a','e','D','upper','price'])
    for k,(z,name) in sorted(best.items()):
        w.writerow([*k,z,name])
    path=HERE/'Residual.csv'
    if '--write' in sys.argv:
        path.write_text(out.getvalue())
    assert path.read_text()==out.getvalue()

if __name__=='__main__':
    run()
