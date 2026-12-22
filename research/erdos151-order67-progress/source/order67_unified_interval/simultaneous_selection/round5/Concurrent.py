"""Optional imports on both signs, separate from the proof of original 33."""
from collections import defaultdict
from hashlib import sha256
from Pair5 import HERE, ROOT, bits, decode, projections, read, save, unrestricted
from Decide import V5, size

if not __debug__:
    raise RuntimeError("Enable assertions")

A3=ROOT/'hall/edge110/round5/one_inactive'
A4=ROOT/'critical_transfer/round5'
A5=ROOT/'active_contacts/round5'
for folder,name,digest in (
    (V5,'Records.csv.gz','d99a09674a3ced60cc2b40b3579a7a87ee19eac2a7b04dc547f459a0381e2091'),
    (A3,'Intake.csv','02414641b0504d2837000829c4eacd18b58902b7056378dedb988d0175697236'),
    (A4,'Records.csv','f1d0e6009b5ef0670ecff7beb16cec3ffe074fd10060ea5fa093ebf1ead48c7a'),
    (A5,'Intake.csv','25960501dc6d29f3b2ae4d6c79d99f62338e284c2775b1e9b35753bd38c9aba4'),
    (A5,'LiveSigned.csv.gz','3c8739f6bf835a114164bc44d708d4e2add1cc52ba7c0712d877925282e37845'),
    (HERE,'Pairs5.csv.gz','13326923a6f4d72718455c3b1570ef4a184724f2aa398d4ebaf63d3e3afe4c30'),
    (HERE,'Relations.csv.gz','719152e67ac6cefae232b230caeb90ab5f59f7f75abd5f257940748799f7edd4'),
    (HERE,'Parents34.csv','15f6f7d3e07b981a153230d93aeee901cd0ec21e6fe6eeaa45a9d4640c0f5093'),
    (HERE,'GreedyCuts.csv','7d63bbd5d9fd13ac4733e8cf66a98c4aa3acd845d0924006d6739f295c53f4f4'),
    (HERE,'Greedy26.csv','aefa5ab081fb160be9fe66e3284e04c360fd5fa95ab898c08682e464adf5459c'),
    (HERE,'RecordCuts.csv','878c17144da84fd1817bb4dd7dd962f01a0fbd11ed02c6cf86ce4470a9b8f435')):
    assert sha256((folder/name).read_bytes()).hexdigest()==digest,name

base={r[:6]:r.retained_Xmask for r in read(V5/'Records.csv.gz') if r.retained_Xmask}
assert size(base)==(5686,355,34689,422877)


def intake(file,expected):
    result={}
    for row in read(file):
        k=row[:6]
        assert k not in result and base[k]==decode(row.input_Xmask)
        x=decode(row.retained_Xmask)
        assert 0<=x<base[k] and not x&~base[k] and row.certificate
        result[k]=x
    assert len(result)==expected
    return result


own=intake(HERE/'RecordCuts.csv',6134)
greedy=intake(HERE/'GreedyCuts.csv',9841)
extra=intake(HERE/'Greedy26.csv',2709)
assert own.items()<=greedy.items() and not extra.keys() & greedy.keys()
small=intake(A3/'Intake.csv',408)
contacts=intake(A5/'Intake.csv',6549)
order={}
for r in read(A4/'Records.csv'):
    k=r[:6]
    assert k not in order and r.a==26 and r.keep==int(r.E>=20 and r.j==1)
    assert r.keep or r.certificate
    order[k]=base[k] if r.keep else 0
assert set(order)=={k for k in base if k[1]==26}
assert len(order)==6480 and sum(not m for m in order.values())==3746
assert all(k[1]==25 for k in small)


def combine(*rules):
    result=base.copy()
    for changes in rules:
        for k,m in changes.items():
            result[k]&=m
    return {k:m for k,m in result.items() if m}


external=combine(small,order,contacts)
total=combine(small,order,contacts,greedy,extra)
assert size(combine(greedy))==(4643,310,24848,292595)
assert [(k,x) for k,m in total.items() for x in bits(m) if x<=80]==[((37,27,30,43,30,2),80)]
summary=[]
for name,table in [('base',base),('own_first',combine(own)),('own',combine(greedy)),
                   ('external',external),('intersection',combine(small,order,contacts,greedy)),
                   ('combined',total)]:
    for h in [*range(34,42),'all']:
        sub={k:v for k,v in table.items() if h=='all' or k[0]==h}
        first=min(sub)
        summary.append((name,h,*size(sub),min(next(bits(m)) for m in sub.values()),*first,hex(sub[first])))
        if h in (34,'all'):
            print(summary[-1])
save('ConcurrentRecords.csv','stage H states groups records record_X lowestX firstH a E D e j firstXmask',summary)

# Only the support theorem imports directly to the original 34-high triples.
initial=lost=0
for row in read(HERE/'Parents34.csv'):
    assert row.H0==34
    m=decode(row.retainedD0)
    initial+=m.bit_count()
    if row.a==26 and row.e0<20:
        lost+=m.bit_count()
        if m:print('Original34 removed',row.a,row.e0,hex(m),tuple(bits(m)))
assert initial==1588 and lost==28
print('Original34 after order-26 floor', initial-lost)

# Intersect exact X rows, not independently reprojected coordinate ranges.
deltas={}
for row in read(A5/'LiveSigned.csv.gz'):
    assert row.transport not in deltas and row.removed_z0mask==row.removed_t0mask==0
    deltas[row.transport]=row
assert len(deltas)==10623
relations=defaultdict(dict)
for rid,x,y in read(HERE/'Relations.csv.gz'):
    assert x not in relations[rid]
    relations[rid][x]=decode(y)
counts=defaultdict(lambda:[0,set(),0])
def count(stage,v,n):
    for group in ('all','positive' if v.c else 'zero'):
        cell=counts[group,stage]
        if n:
            cell[0]+=1
            cell[1].add(v.id)
            cell[2]+=n

seen=set()
for v in read(HERE/'Pairs5.csv.gz'):
    assert v.transport not in seen and v.j==1 and 26<=v.a<=31
    seen.add(v.transport)
    k=v.H,v.a,v.E,v.D,v.e,v.j
    r=v.reverseH,v.a,v.E,v.reverseD,v.e,v.j
    X,Y,S=map(decode,(v.inputXmask,v.inputReverseXmask,v.inputSumMask))
    assert not X&~base[k] and not Y&~base[r]
    assert k not in small and r not in small
    assert (k in greedy)==(r in greedy)==bool(v.pathExcluded)
    assert (k in extra or r in extra) <= (v.a==26)
    assert (not order.get(k,1))==(not order.get(r,1))==(v.a==26)
    d=deltas.pop(v.transport,None)
    if d:
        assert d.id==v.id
        assert not any(m&~b for m,b in zip(d[-3:],(X,Y,S)))
        X^=d.removed_Xmask
        Y^=d.removed_reverseXmask
        S^=d.removed_sumMask
    assert X and Y and S and not X&~contacts.get(k,base[k]) and not Y&~contacts.get(r,base[r])
    p=projections(unrestricted(X,Y,S))
    assert p[:3]==(X,Y,S)
    count('input',v,v.inputPairs)
    count('order26_only',v,v.inputPairs if v.a!=26 else 0)
    count('contacts_outer',v,p[3])
    count('external_outer',v,p[3] if v.a!=26 else 0)
    # Whole masks of a completed key may only narrow a joint fibre.
    # Check containment directly in the independently rebuilt signed masks.
    rel=relations[v.jointRelation]
    assert sum(y.bit_count() for y in rel.values())==v.jointPairs
    new=0
    for x,y in rel.items():
        if not external.get(k,0)>>x&1:
            continue
        z=y&external.get(r,0)
        assert not z or (X>>x&1 and not z&~Y and not (z<<x)&~S)
        new+=z.bit_count()
    assert 0<=new<=v.jointPairs
    count('joint',v,v.jointPairs)
    count('external_joint',v,new)
    count('external_joint_board',v,0 if v.boardExcluded else new)
    count('external_joint_board_order31_surplus',v,
          new if v.certificate=='PathRank.md' and not v.boardExcluded else 0)
    assert v.pairs==0 and v.relationID==0
    count('combined',v,0)

assert len(seen)==53860 and not deltas
assert counts['all','order26_only'][0]==50720 and len(counts['all','order26_only'][1])==80
rows=[(g,s,n,len(ids),p,'|'.join(map(str,sorted(ids)))) for (g,s),(n,ids,p) in counts.items()]
save('ConcurrentPairs.csv','cut stage routes ids pairs originalIDs',rows)
for row in rows:
    print(row[:5])
