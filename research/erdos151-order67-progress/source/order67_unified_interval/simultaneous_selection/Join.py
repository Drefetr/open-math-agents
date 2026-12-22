"""Join original H=33 rows to the inactive profiles at the same H and e."""
from pathlib import Path
import csv
import sys
import io
if not __debug__:
    raise SystemExit('Enable assertions')
HERE=Path(__file__).resolve().parent

def key(r):
    return tuple(int(r[i]) for i in ('a','e','D'))

def run():
    with (HERE/'Original33.csv').open(newline='') as f:
        original={}
        for row in csv.DictReader(f):
            if row['status']!='open':
                continue
            k=key(row)
            x=int(row['X_min'])
            original[k]=min(x,original.get(k,x))
    with (HERE.parent/'inactive_recurrence'/'profiles.csv').open(newline='') as f:
        active={key(r):r for r in csv.DictReader(f) if r['H']=='33' and r['reduced']=='0'}
    assert len(original)==514 and original.keys()<=active.keys()
    out=io.StringIO()
    w=csv.writer(out,lineterminator='\n')
    w.writerow('a e D inactive X_min m E_values first_exception_p defect_mask slack_mask K_min K_max'.split())
    for k,x in sorted(original.items()):
        a,e,d=k
        r=active[k]
        assert int(r['r'])==34-a and e<=24 and d<=31
        m=24 if a==24 else 25
        assert 2*106-8*24+8>e
        allowed=[E for E in range(14,e+1,2) if 2*E>a and (a>24 or E>=20)]
        assert allowed
        possible=[p for p in range(6) if a-1>=25 and 2*(e-8-2*p)>a-1]
        assert possible==([0] if e==22 and 26<=a<=28 else [0,1] if e==24 and 26<=a<=28
                          else [0] if e==24 and 29<=a<=32 else [])
        w.writerow([a,e,d,34-a,x,m,'|'.join(map(str,allowed)),'|'.join(map(str,possible)),
                    r['defect_mask'],r['slack_mask'],r['K_min'],r['K_max']])
    path=HERE/'Open33.csv'
    if '--write' in sys.argv:
        path.write_text(out.getvalue())
    assert path.read_text()==out.getvalue()
    print(len(original),'open triples also present at reduced=0, H=33 in the inactive projection')
    print(sum(k[0]>24 for k in original),'have the conditional order-25 bound')
if __name__=='__main__':
    run()
