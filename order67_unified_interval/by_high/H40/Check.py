"""Check the exact H40 projection and price targets. Run replay.sh to score the links."""
import csv
import gzip
from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("assertions required")
here = Path(__file__).resolve().parent
assert sys.argv[1:] in ([], ["--emit"])

def read(path):
    with (here/path).open() as f:
        return list(csv.reader(f))

for name,digest in {
    "Round17.csv.gz":"306697cf17ff448cacfc17aded7ed00839643169dd35890c640f5e6d0bcdb0d6",
    "Populations.csv":"cd20d1fae46118d4e1e0808f7a616aecf373d9e7d1eb5d339201e261ec38adb7",
    "Transfer.cpp":"76ed19dd4e788faeebcb5da872647563f237dee5fd09d7889dd1e97906630b6a",
    "Match.cpp":"be17ba9e5e1179e3c8db362cb4f3eb2b654eb3f83540d5b5af0a09bc97ad13c1",
    "Strict125.txt":"13e5940765f5b758d38872a429f5b978d00d4c98e8ed6da6fdb83075bc99812e",
    "Prices126.txt":"3051049f0e9685028b036d631155761f7be454750efb845501b9bdec04e36bb3",
}.items():
    assert sha256((here/name).read_bytes()).hexdigest()==digest,name

targets = {(int(r[0]),int(r[1])) for r in read('Populations.csv')[1:]}
mh,*margins=read("Margins.csv")
assert mh==["edges","id","upper_bound"]
assert len(margins)==len(targets)==57
assert {(int(m),int(j))for m,j,v in margins if int(v)<0}==targets
for m,name,count in [(125,'Strict125.txt',8),(126,'Prices126.txt',32)]:
    lines=(here/name).read_text().splitlines()
    assert len(lines)==count
    for line in lines:
        mode,n,k,*tail=map(int,line.split())
        assert len(tail)==5*n+k and k>0
        for j in tail[:k]:
            targets.remove((m,j))
assert not targets

with gzip.open(here/"Round17.csv.gz","rt") as f:
    header,*records=csv.reader(f)
assert header=="H a E D e j Xmask Xmin Xmax near".split()
before={}
counts=Counter()
pairs=Counter()
removed=[header[:7]+["lemma"]]
after=[header]
for r in records:
    if r[0]!="40": continue
    H,a,E,D,e,j,mask,lo,hi,near=map(int,r)
    key=(H,a,E,D,e,j)
    assert key not in before and mask>0
    assert 80<lo==(mask & -mask).bit_length()-1 and hi==mask.bit_length()-1 and near==0
    assert a==27 and j==1 and E%2==e%2==0 and 34<=E<=e<=36 and e<=D<=55
    before[key]=mask
    group=(a,4*a+E//2,4*a+e//2,j)
    counts[group]+=1
    pairs[group]+=mask.bit_count()
    # C125 also excludes the paired 125-witness construction in U=126.
    lemma="C125" if E==34 else ("C125+P126" if D>=38 else "C125+L126")
    removed.append(r[:7]+[lemma])
assert counts=={(27,125,125,1):22,(27,125,126,1):18,(27,126,126,1):18}

def check_file(name,rows):
    if sys.argv[1:]:
        with (here/name).open("w",newline="") as out:
            csv.writer(out,lineterminator="\n").writerows(rows)
    assert read(name)==rows
check_file("Residual.csv",after)
check_file("Removed.csv",removed)
covered={key:0 for key in before}
survive={}
for name in ("Removed.csv","Residual.csv"):
    for row in read(name)[1:]:
        *key,bits=map(int,row[:7])
        key=tuple(key)
        assert bits>0 and not (bits & covered[key]) and bits & ~before[key]==0
        covered[key]|=bits
        if name=="Residual.csv":
            assert key not in survive
            survive[key]=bits
            assert tuple(map(int,row[7:]))==((bits&-bits).bit_length()-1,bits.bit_length()-1,0)
assert covered==before
def stats(data):
    return len({k[:4] for k in data}),len({k[:3] for k in data}),len(data),sum(m.bit_count() for m in data.values())
assert stats(before)==(40,2,58,900) and stats(survive)==(0,0,0,0)
for group in counts:print(group,counts[group],pairs[group])
print("H40 states, groups, records, record/X pairs", stats(before),"->",stats(survive))
