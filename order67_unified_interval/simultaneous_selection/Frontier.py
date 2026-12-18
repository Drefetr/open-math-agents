"""Combine the original H=33 certificates. Run the source replays including upper/Residual.py and upper/Anchor.py first.

Take the induced-excess cap e<=46 from upper/Upper33.md. In the e<=20
range P_zero=1 means no active vertex has bare degree five. Elsewhere
the field is blank and a row covers both cases. At active order 24 every
minimal witness spans A by the embedded order floor. Its >=106 edges
(../critical_transfer/Frontier.md) are all in J, so e>=2*106-8*24=20.
The upper limit of 108 edges on a minimal witness does not cap J.
This joins necessary bounds on the initial population only.
"""
from collections import Counter
import csv
import io
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit('Enable assertions')
HERE=Path(__file__).resolve().parent

def load(name,fields):
    data={}
    with (HERE/name).open(newline='') as src:
        for row in csv.DictReader(src):
            key=tuple(int(row[k]) for k in fields.split())
            assert key not in data,(name,key)
            data[key]=row
    return data

def combine():
    small=load('SmallProfiles.csv','a e D P_zero')
    upper=load('upper/Profiles33.csv','T e D')
    reinsert=load('ReinsertionProfiles.csv','a e D')
    residual=load('upper/Residual.csv','a e D')
    collapse=load('upper/Collapse.csv','a e D')
    domain={(a,e,D) for a in range(24,35) for e in range(14,47,2)
            if a<2*e for D in range(e,5*a+1)}
    assert set(upper)==domain and domain<=set(reinsert)
    assert set(small)=={(a,e,D,p) for a,e,D in domain if e<=20
                        for p in (0,1) if not p or D>=a}
    assert set(collapse)=={z for z in domain if z[1]==40 and z[0]>=28}
    for key in sorted(domain):
        a,e,D=key
        u,r=upper[key],reinsert[key]
        assert u['outcome']==('excluded' if int(u['upper_numerator'])<0 else 'open')
        assert r['status']==('X' if int(r['X_min'])>132 else 'passes_X')
        for p in ((None,) if e>20 else (0,1) if D>=a else (0,)):
            bounds={'reinsertion_'+r['price']:int(r['X_min'])}
            rejected=[]
            if u['outcome']=='excluded':
                rejected.append('upper_'+u['best_price'])
            if e in (26,28,30,32) and u['outcome']=='open':
                rejected.append(('triple' if D-e<=7 else 'boundary')+str(e))
            if (a,e) in ((33,24),(34,24),(34,22)) and D-e<=18:
                rejected.append('anchor24')
            if key in residual and int(residual[key]['upper'])<0:
                rejected.append('residual_'+residual[key]['price'])
            if key in collapse:
                assert int(collapse[key]['upper'])<0
                rejected.append('collapse')
            if a==24 and 8*a+e<2*106:
                rejected.append('order24_106')
            if p is not None:
                s=small[a,e,D,p]
                bounds['small_'+s['selection']]=int(s['X_min'])
                assert s['status']==('debt' if D-e>int(s['q_max']) else
                                     'X' if int(s['X_min'])>132 else 'open')
                if s['status']=='debt':
                    rejected.append('small_q'+str(p))
            floor=max(bounds.values())
            selection='+'.join(k for k in bounds if bounds[k]==floor)
            if floor>132:
                rejected.append('X_'+selection)
            yield (a,e,D,'' if p is None else p,D-e,floor,selection,
                   'excluded' if rejected else 'open','+'.join(rejected))

def run():
    rows=list(combine())
    buf=io.StringIO()
    writer=csv.writer(buf,lineterminator='\n')
    writer.writerow(['a','e','D','P_zero','q','X_min','selection','status','rejected_by'])
    writer.writerows(rows)
    path=HERE/'Original33.csv'
    if '--write' in sys.argv:
        path.write_text(buf.getvalue())
    assert buf.getvalue()==path.read_text()
    left=[r for r in rows if r[-2]=='open']
    assert (len(rows),len(left),len({r[:3] for r in left}))==(24122,551,514)
    assert min(r[5] for r in left)==37
    assert {r[1] for r in left}==set(range(14,25,2))
    print('Rows',len(rows),'open',len(left),'distinct (a,e,D) open',len({r[:3] for r in left}))
    print('Rejections by first reason',Counter(r[-1].split('+')[0] for r in rows if r[-1]))
    print('e rows distinct a_min a_max D_min D_max q_max X_min P_zero_rows')
    for e in sorted({r[1] for r in left}):
        rem=[r for r in left if r[1]==e]
        a,_,D,p,q,X,*_=zip(*rem)
        print(e,len(rem),len({r[:3] for r in rem}),min(a),max(a),min(D),max(D),max(q),min(X),p.count(1))
    print('Rows by active order',sorted(Counter(r[0] for r in left).items()))

if __name__=='__main__':
    run()
