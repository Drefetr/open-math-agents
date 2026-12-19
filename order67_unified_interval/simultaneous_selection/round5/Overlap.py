"""Separate comparison to the later order-25 intake. No new graph assertion."""
from Pair5 import read, save, HERE, ROOT, decode
from Decide import V5, size
from hashlib import sha256

if not __debug__:
    raise RuntimeError("Enable assertions")
other=ROOT/'hall/edge110/round5/one_inactive/Intake.csv'
assert sha256(other.read_bytes()).hexdigest()=='02414641b0504d2837000829c4eacd18b58902b7056378dedb988d0175697236'
base={v[:6]:v.retained_Xmask for v in read(V5/'Records.csv.gz') if v.retained_Xmask}
tables=[]
for file in (HERE/'RecordCuts.csv',other):
    changes={}
    for row in read(file):
        k=row[:6]
        assert k not in changes and decode(row.input_Xmask)==base[k] and not decode(row.retained_Xmask)
        changes[k]=row.certificate
    tables.append(changes)
ours,later=tables
assert len(later)==408 and not ours.keys()&later.keys()
assert all(k[1]==25 and 34<=k[0]<=41 for k in later)
assert all(v.a>=26 for v in read(HERE/'Pairs5.csv.gz'))
rows=[]
for h in [*range(34,42),'all']:
    common={k:v for k,v in base.items() if h=='all' or k[0]==h}
    one={k:v for k,v in common.items() if k not in ours}
    two={k:v for k,v in one.items() if k not in later}
    rows.append((h,*size(one),*size(two)))
save('Overlap.csv','H own_states own_groups own_records own_record_X combined_states combined_groups combined_records combined_record_X',rows)
print('Separate order-25 overlay',rows[0],rows[-1])
