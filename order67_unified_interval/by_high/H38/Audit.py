"""Independent bit partition and group audit. No imports from the search."""
from collections import Counter, defaultdict
import csv
import gzip
from hashlib import sha256
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions required")
root=Path(__file__).resolve().parent
src=root.parent/'H39/Round17.csv.gz'
assert sha256(src.read_bytes()).hexdigest()=='306697cf17ff448cacfc17aded7ed00839643169dd35890c640f5e6d0bcdb0d6'


def expanded(path,ledger=False):
    keys=set()
    bitset=set()
    with gzip.open(path,'rt',newline='') as f:
        head,*rows=csv.reader(f)
    assert head[:6]==['H','a','E','D','e','j']
    for row in rows:
        if path==src and row[0]!='38':
            continue
        k=tuple(map(int,row[:6]))
        assert k[0]==38 and k not in keys
        keys.add(k)
        v=int(row[6])
        assert 0<v<2**153
        bits=[i for i in range(153) if v & 2**i]
        if ledger:
            assert row[7] in ('ORDERED','NO27','FLOOR28','FLOOR29','OVERLAP28','COVER38')
        else:
            assert list(map(int,row[7:]))==[min(bits),max(bits),sum(2**(i-67) for i in bits if 67<=i<=80)]
        bitset.update((*k,i) for i in bits)
    return bitset


allbits=expanded(src)
alive=expanded(root/'After.csv.gz')
lost=expanded(root/'Removed.csv.gz',True)
assert not alive.intersection(lost) and alive.union(lost)==allbits
assert len(lost)==24972
summary=tuple(len({x[:n] for x in alive}) for n in (4,3,6,7))
assert summary==(216,15,714,6100)
counts=Counter()
keys=defaultdict(set)
xs=defaultdict(set)
for H,a,E,D,e,j,x in alive:
    g=a,4*a+E//2,4*a+e//2,j
    counts[g]+=1
    keys[g].add((E,D,e))
    xs[g].add(x)
expected={(a,U,I,j) for a,j,lo,hi,top in [(28,1,125,129,129),(29,1,127,132,135),
                                         (29,1,133,136,136),(29,2,133,136,136)]
          for U in range(lo,hi+1) for I in range(U,top+1)}
assert set(counts)==expected and len(expected)==74
with (root/'Groups.csv').open() as f:
    head,*rows=csv.reader(f)
for row in rows:
    g=tuple(map(int,row[:4]))
    expected.remove(g)
    assert list(map(int,row[4:]))==[len(keys[g]),counts[g],sum(2**x for x in xs[g]),min(xs[g]),max(xs[g])]
assert not expected
print("H=38 bit partition verified",len(allbits),len(lost),summary)
