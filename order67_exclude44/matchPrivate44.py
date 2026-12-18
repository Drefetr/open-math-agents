"""Match freshly generated graphs to every catalogue used by the private-group tests."""
from collections import Counter, defaultdict
from pathlib import Path
import sys
if not __debug__:
    raise RuntimeError("Assertions are required")

sys.path.insert(0, "prior/order67_forty_six_exclude94")
from Order67PrivateGroups import DATA

def decode(line):
    n=ord(line[0])-63
    stream=''.join(f'{ord(c)-63:06b}' for c in line[1:])
    out=[0]*n
    for j in range(n):
        for i in range(j):
            if stream[j*(j-1)//2+i]=='1':
                out[i] |= 1<<j
                out[j] |= 1<<i
    return out

def validate(a):
    n=len(a)
    for i,row in enumerate(a):
        assert 0 <= row < 1<<n and not row>>i&1
        for j,b in enumerate(a):
            assert row>>j&1 == b>>i&1
            if row>>j&1: assert not b&row

def labels(a):
    # A cheap permutation invariant used only to group candidates.
    return [tuple(sorted(b.bit_count() for j,b in enumerate(a) if row>>j&1)) for row in a]

def isomorphic(a,b):
    x,y=labels(a),labels(b)
    n=len(a)
    choices=[[j for j in range(n) if y[j]==u] for u in x]
    def extend(mapping,used):
        if len(mapping)==n:
            assert sorted(mapping.values())==list(range(n))
            assert all(sum(1<<mapping[j] for j in range(n) if a[i]>>j&1)==b[mapping[i]]
                       for i in range(n))
            return True
        i=min((k for k in range(n) if k not in mapping),
              key=lambda k:(len(choices[k]),-sum(a[k]>>z&1 for z in mapping)))
        for j in choices[i]:
            if not (used>>j&1) and all(a[i]>>u&1 == b[j]>>v&1 for u,v in mapping.items()):
                mapping[i]=j
                if extend(mapping,used | (1<<j)): return True
                del mapping[i]
        return False
    return extend({},0)

def main():
    lists=dict(DATA)
    for path in sorted(Path('prior').glob('*/r3*.g6')):
        n=int(path.stem.split('_')[1])
        rows=path.read_text().splitlines()
        if n in lists:
            assert set(lists[n])==set(rows)
        lists[n]=rows
    expected={5:9,6:15,7:9,8:3,10:313,11:105,12:12,13:1,16:2576,17:7}
    assert {n:len(v) for n,v in lists.items()}==expected
    buckets=defaultdict(list)
    for n,rows in lists.items():
        for line in rows:
            a=decode(line)
            assert len(a)==n
            validate(a)
            buckets[tuple(sorted(labels(a)))].append(a)
    counts=Counter()
    cycles=0
    for line in sys.stdin:
        n,h,*a=map(int,line.split())
        if (n,h)==(5,2):
            validate(a)
            assert len(a)==n and all(row.bit_count()==2 for row in a)
            cycles+=1
            continue
        assert n==len(a) and h==(3 if n<=8 else 4 if n<=13 else 5)
        validate(a)
        options=buckets[tuple(sorted(labels(a)))]
        for i,b in enumerate(options):
            if isomorphic(a,b):
                options.pop(i)
                break
        else:
            raise AssertionError(('missing graph',n,h,a))
        counts[n]+=1
    assert cycles==1 and counts==expected and not any(buckets.values())
    print("Matched private-group graphs by order",sorted(counts.items()))
if __name__ == "__main__":
    main()
