"""Integer replay for original X and the H-preserving pure reduction."""
import csv
import io
import json
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE/'upper'))
import Upper33 as U
import Upper40 as W
import Reinsertion as R
S=U.V.B.SCALE
if not __debug__:
    raise SystemExit('Enable assertions')

def model(H,clean):
    M=R.model(H)
    W.clip(M)
    M.keys += [('cl',0),('cl',1)]
    if clean:
        M.keys.append('block')
    old,M.cols=M.cols,[]
    for v,s,c in old:
        if v[0]=='cut':
            _,a,e,d,L=v
            if a==24 and (e<20 or e>26): continue
            if e<=40:
                K=min(1056,766+102*(d-e))
                c['old']=3*min(K,L)
                c['reinsertion']=40*c['old']
        if clean and v[0]=='vertex':
            _,d,b,t,k,f,r,a=v[:8]
            if b>=6 and 2<=d-b<=4:
                if d-b-a<2:continue
                if b>=9 and v[8]>d-b-2:continue
                c['block']=-2
            if d>b:s=0
        if clean and v[0]=='mark':
            c['block']=sum(int(p[0]>=6 and q[0]==5 and not q[2]) for p,q in (v[1:],v[1:][::-1]))
        M.add(v,s,c)
    M.start=len(M.cols)
    return M

def replay():
    prices=json.loads((HERE/'IntervalPrices.json').read_text())
    out=io.StringIO()
    w=csv.writer(out,lineterminator='\n')
    w.writerow('H cap_numerator e_cap X_numerator X fixed_pure_numerator fixed_pure colour_X colour_fixed_pure'.split())
    for H in range(33,44):
        cap,first,second=prices[str(H)]
        a=U.contact_cap(H).verify(cap,False)
        top=2*((62000*S+a)//(2000*S))
        assert 18<=top<=102
        assert 132*(first.get('old',0)+40*first.get('reinsertion',0))>=1000*S
        b=model(H,False).verify(first,False)
        c=model(H,True).verify(second,False)
        X=max(0,-(b//(1000*S)))
        Y=max(0,-(c//(1000*S)))
        cx=max(0,(1269*(67-H)-492*H+693)//694)
        cy=max(0,(231*(67-H)-160*H+90)//91)
        w.writerow((H,a,top,b,X,c,Y,cx,cy))
        print(H,top,X,Y,cx,cy,flush=True)
    path=HERE/'Interval.csv'
    if '--write' in sys.argv:
        path.write_text(out.getvalue())
    assert path.read_text()==out.getvalue()
if __name__=='__main__':
    replay()
