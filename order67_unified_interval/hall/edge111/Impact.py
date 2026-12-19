"""Run against the unmodified v3 Hist42.csv.gz."""
from pathlib import Path
import csv,gzip,sys,hashlib
from collections import Counter
if not __debug__: raise RuntimeError("Enable assertions")
src=Path(sys.argv[1])
assert hashlib.sha256(src.read_bytes()).hexdigest()=="ed1c436b3649ae49edae91e0380a3103f0c35b87e6e5ab95cb329c77f44ffd1c"
with gzip.open(src,'rt') as f:
    rows=[{k:int(x) for k,x in v.items()} for v in csv.DictReader(f)]
assert len(rows)==16518
def report(rows):
    print('histograms',len(rows),'pairs',sum(v['Xmask'].bit_count() for v in rows))
    for E in (16,18,20,22):
        t=[v for v in rows if v['E']==E]
        print(E,len(t),len({v['D'] for v in t}),len({(v['D'],v['e']) for v in t}),min((v["Xmin"] for v in t),default=None),max((v["Xmax"] for v in t),default=None),sum((v['Xmask']>>(E+63))&1 for v in t))
report(rows)
def allowed(v,restored):
    B,e,u=v["aa"],v["e"],v["u"]
    if B>3:return True
    if B==3 and e==22 and v["D"]!=22:return False
    if restored and B==2 and e+u>21:return False
    m=v["m5"]+v["m6"]+v["m7"]
    c=v["D"]-e-u
    return 660*(e+2*B)+450*u+78*15+max(0,102*c-168*m)<=19770+102*B
report([v for v in rows if allowed(v,False)])
good=[v for v in rows if allowed(v,True)]
report(good)
print('Remaining at e=22',Counter((v['E'],v['aa'],v['u']) for v in good if v['e']==22))
assert (len(good),sum(v['Xmask'].bit_count() for v in good))==(16326,345960)
assert len({(v['E'],v['D']) for v in good})==113
assert len({(v['E'],v['D'],v['e']) for v in good})==221
assert all((v['aa'],v['u'],v['D'])==(3,0,22) for v in good if v['e']==22)
assert [v['Xmask'] for v in good if v['E']==22]==[(1<<130)-(1<<90)]
report([v for v in good if v["e"]<22])
