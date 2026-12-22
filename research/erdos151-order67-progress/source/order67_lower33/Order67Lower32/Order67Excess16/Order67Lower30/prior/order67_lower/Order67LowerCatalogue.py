"""Catalogue certificate for T_10(39) >= 118.

Source for catalogue size: Goedgebeur–Radziszowski (2013), Table 15,
https://doi.org/10.37236/2824 . The per-graph checks are independent.
Pass the .g6.gz file listed at https://houseofgraphs.org/meta-directory/minimal-ramsey
or use the bundled copy. No third-party Python packages are required.
"""
from collections import Counter
from pathlib import Path
import gzip
import hashlib
import sys
from Order67LowerFloors import propagate,compare
if not __debug__:
    raise SystemExit("Run with assertions enabled")

def bits(m):
    while m:
        u=m&-m
        yield u.bit_length()-1
        m^=u

def decode(line):
    assert len(line)==84 and line[0]==95 and all(63<=x<=126 for x in line)
    g=[0]*32
    k=0
    for i in range(32):
        for j in range(i):
            if ((line[1+k//6]-63)>>(5-k%6))&1:
                g[i]|=1<<j
                g[j]|=1<<i
            k+=1
    return g

def signature(g,root=None):
    # Equal isomorphism types have identical signatures. A collision would
    # require a further check. The final assertion rules out all collisions.
    col=[v.bit_count()+32*(i==root) for i,v in enumerate(g)]
    hist=[]
    for _ in range(12):
        labels=[(col[i],tuple(sorted(col[j] for j in bits(v)))) for i,v in enumerate(g)]
        keys=sorted(set(labels))
        ranks={v:i for i,v in enumerate(keys)}
        hist.append(tuple(sorted(labels)))
        if len(set(col))==len(keys):
            break
        col=[ranks[v] for v in labels]
    return tuple(hist)

def indep(g,m,k):
    # Include or discard the least remaining vertex, pruning only by size.
    if k==0:
        return True
    while m.bit_count()>=k:
        u=m&-m
        m^=u
        if indep(g,m&~g[u.bit_length()-1],k-1):
            return True
    return False

def verify(source):
    archive=source.read_bytes()
    assert hashlib.sha256(archive).hexdigest()=='17973f8fa745158a5fa8fdfd0b8d66a0a6961bbab5bf8ed4c747b32b072bfaeb'
    graphs=[decode(line) for line in gzip.decompress(archive).splitlines()]
    assert len(graphs)==6592
    counts=Counter()
    groups={}
    for g in graphs:
        ds=[v.bit_count() for v in g]
        assert sum(ds)==162
        assert all(not (v&g[j]) for v in g for j in bits(v))
        assert not indep(g,2**32-1,10)
        groups.setdefault(signature(g),[]).append(g)
        if max(ds)<=6:
            assert min(ds)>=4
            codeg=max((v&w).bit_count() for i,v in enumerate(g) for w in g[:i])
            counts[codeg]+=1
            assert codeg>=3
    for group in groups.values():
        if len(group)>1:
            rooted=[tuple(sorted(signature(g,i) for i in range(32))) for g in group]
            assert len(set(rooted))==len(group)
    assert counts=={3:754,4:2338}
    print(len(graphs),"distinct valid graphs, of which",sum(counts.values()),"have maximum degree <= 6")
    print("Maximum codegrees in that subset",dict(counts))

if __name__=="__main__":
    verify(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('Ramseygraphs_3_10_32_e81.g6.gz'))
    rows=propagate({(10,39):118,(11,47):168,(12,51):178,(12,58):261})
    print("n T13(n) minimum_drop f_n[0..13]")
    compare(rows)
