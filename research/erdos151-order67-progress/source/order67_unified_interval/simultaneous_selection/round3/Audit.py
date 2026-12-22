"""Check the published partition and projections independently of the price code."""
import csv
import gzip
from collections import Counter, defaultdict
from functools import cache
from pathlib import Path

if not __debug__:
    raise RuntimeError('Enable assertions')
HERE=Path(__file__).resolve().parent


def rows(file):
    with (gzip.open if file.endswith('.gz') else open)(HERE/file,'rt',newline='') as f:
        for row in csv.DictReader(f):
            yield {k:(int(v,0) if v.startswith('0x') or v.isdecimal() else v)
                   for k,v in row.items()}


def first(x):
    assert x>0
    return (x&-x).bit_length()-1


profiles=defaultdict(list)
for row in rows('Supports.csv.gz'):
    i,o,p,m,t,u,v,L=row.values()
    assert (p|m)&~o==0 and u and v and max(u.bit_length(),v.bit_length())<=t+1
    profiles[i].append((o,p,m,t,u,v,L))


@cache
def check(i,a,n,r,s,l,h,old):
    for o,p,m,t,u,v,L in profiles[i]:
        assert o<1<<n and o.bit_count()<=34-a and p.bit_count()==r and m.bit_count()==s
        assert old>>t&1 and not (u&~l or v&~h)
    return min(z[-1] for z in profiles[i])


@cache
def project(left,right,L,U):
    sums=[x+y for x in range(first(left),left.bit_length()) if left>>x&1
          for y in range(first(right),right.bit_length()) if right>>y&1 and L<=x+y<=U]
    assert first(left)+right.bit_length()-1>=L and first(right)+left.bit_length()-1>=L
    assert max(sums)==U
    return min(sums)


original=list(rows('../Open33.csv'))
parents={r['id']:r for r in rows('Parents.csv')}
assert set(parents)=={r['id'] for r in rows('../transition/Original5.csv') if r['outcome']=='open'}
data={}
for file in ['Survivors.csv.gz','Eliminated.csv.gz']:
    for row in rows(file):
        k=row['transport']
        assert k not in data
        data[k]=row
count=defaultdict(Counter)
keys=defaultdict(set)
reverse=set()
tight={r['transport']:r for r in rows('Tight.csv')}
Z=set()
used=set()
summed=defaultdict(list)
both=Counter()
signs=iter(rows('../../integration/round3/v1/Signs.csv.gz'))
for k,r in enumerate(rows('../../integration/Transport.csv.gz'),1):
    i=r['id']
    if i not in parents:
        continue
    z=data.pop(k)
    for name in 'id H a E D e c c0 plusAA plusAO signedD reverseH reverseD'.split():
        assert z[name]==r[name]
    a,E,n,H,G=(z[x] for x in ('a','E','n','H','reverseH'))
    assert n==r['support']
    assert (z['e0'],z['D0'])==(original[i]['e'],original[i]['D'])
    assert z['signedD']+z['reverseSignedD']==2*z['D0']-z['e0']+z['e']-z['c0']+z['c']
    u,v=67-H-a,67-G-a
    reason=z.get('reason','open')
    count[i][reason]+=1
    if reason!='Pages':
        fixed=next(signs)
        assert all(fixed[name]==v for name,v in r.items())
    if all(2*(x-E)==124+7*t for x,t in ((r['minX'],u),(r['reverseMinX'],v))):
        T=tight.pop(k)
        assert T['outcome']==('surplus' if reason=='open' else reason)
        assert T['newX']>T['oldX'] and T['newReverseX']>T['oldReverseX']
        both[H,reason]+=1
    if reason!='open':
        continue
    assert z['z0mask'] and first(z['z0mask'])>=r['z0lo'] and z['z0mask'].bit_length()<=r['z0hi']+1
    used.add(z['supportID'])
    floor=check(z['supportID'],a,n,u,v,z['prePlus'],z['preMinus'],original[i]['defect_mask'])
    assert first(z['Xmask'])==z['Xlo']>=r['minX']
    assert first(z['reverseXmask'])==z['reverseXlo']>=r['reverseMinX']
    assert not z['z0mask'] & ~fixed['z0mask']
    assert z['sumHi']<=fixed['sumHi']
    assert project(z['Xmask'],z['reverseXmask'],max(floor,fixed['sumLo']),z['sumHi'])==z['sumLo']
    summed[u+v].append(z['sumLo']-2*E)
    keys[H,a,E,z['D']].add(i)
    reverse.add((G,a,E,z['reverseD']))
    if not z['c']:
        Z.add(i)
assert next(signs,None) is None
assert not data and not tight and used==set(profiles)
assert both=={(37,'open'):1,(40,'open'):64,(40,'split'):21}
assert set(count)==set(parents)
for i,row in parents.items():
    assert row['total']==sum(count[i].values()) and all(row[k]==v for k,v in count[i].items())
    assert sum(list(row.values())[6:])==row['total']
assert set(parents)-Z=={*range(369,379),389,390,*range(394,402),*range(403,408),424,425}
assert Z=={i for i,c in count.items() if c['open']}
for row in rows('Successors.csv'):
    H,a,E,D,mask,n=row.values()
    ids=keys.pop((H,a,E,D))
    assert mask==sum(1<<i for i in ids) and len(ids)==n
assert not keys and len(reverse)==136
assert [(len(summed[j]),min(summed[j])) for j in range(5)]==[
    (45509,126),(5536,133),(2806,136),(6,142),(3,146)]
print('Partition and masks OK, zero-cut routes at all',len(Z),'surviving origins.')

# Independent reduced impact of Stars before intersecting other round-three work.
hits=defaultdict(list)
for row in rows('../../integration/Latest.csv.gz'):
    if (row['a'],row['E'])==(31,16):
        hits[row['H']].append(row['D'])
assert {h:(len(set(d)),len(d)) for h,d in hits.items()}=={34:(13,38),35:(23,116),36:(29,212)}
print('Reduced Stars impact 65 states, 366 records.')
