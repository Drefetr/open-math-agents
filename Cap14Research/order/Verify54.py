"""Standalone integer verification for the P54 head certificate (no graph package).

Run Python 3.11 or later with assertions enabled. All masks number the edge
(i,j), i>j, at bit i*(i-1)//2+j. Base-sixteen vectors read vertex 0 first.
The proof of completeness appears in Manifest54.md.
"""
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
if not __debug__:raise RuntimeError("Enable assertions")
source=Path(__file__).with_name('heads54.json')
book=json.loads(source.read_bytes())
assert set(book)=={'max','sat','head','root'}
assert all(len(v)==10 for v in book.values())
assert book['max'][0]==[0]
print('manifest',source.stat().st_size,sha256(source.read_bytes()).hexdigest())

def integer(x,upper):
    assert type(x)==int and 0<=x<upper
    return x
def edge(i,j):
    if i==j:return 0
    if i<j:i,j=j,i
    return 1<<(i*(i-1)//2+j)
def vector(code):
    integer(code,16**n)
    return [(code>>(4*i))&15 for i in V]
def adjacent(M,i,j):return bool(M&edge(i,j))
def matrix(M):
    return integer(M,1<<(n*(n-1)//2))
def check_iso(M,dst,idx,code):
    p=vector(code)
    assert sorted(p)==list(V)
    R=dst[integer(idx,len(dst))]
    assert all(adjacent(M,i,j)==adjacent(R,p[i],p[j]) for i,j in pairs)
def covers(M,listing):
    assert M in listing
def verify_maps(rows,dst):
    table=set()
    for M,k,p in rows:
        matrix(M)
        check_iso(M,dst,k,p)
        table.add(M)
    return table
def triangle(M,i,j,k):return adjacent(M,i,j) and adjacent(M,i,k) and adjacent(M,j,k)
def maximal(M):
    for i,j in pairs:
        if adjacent(M,i,j):continue
        common=[v for v in V if adjacent(M,i,v) and adjacent(M,j,v)]
        if not any(adjacent(M,x,y) for x,y in combinations(common,2)):return False
    return True
def k4free(M):
    return all(not all(adjacent(M,i,j) for i,j in combinations(f,2)) for f in combinations(V,4))
def sat_walk(M):
    global visits
    visits+=1
    if n==9 and M.bit_count()<23:return
    last=n-1
    nbrs=[i for i in range(last) if adjacent(M,i,last)]
    if any(sum(adjacent(M,i,j) for j in V)<len(nbrs) for i in V):return
    for i,j,k in combinations(nbrs,3):
        if not triangle(M,i,j,k):continue
        for x,y in combinations([i,j,k],2):
            sat_walk(M^edge(x,y))
        return
    if maximal(M):covers(M,accepted)
def exceptional(M):
    if n!=9:return False
    # Exactly three pairwise-disjoint independent triples with complete joins.
    parts={tuple(j for j in V if not adjacent(M,i,j)) for i in V}
    return len(parts)==3 and all(len(s)==3 for s in parts) and all(
        adjacent(M,i,j)==(not any(i in s and j in s for s in parts)) for i,j in pairs)
def verify_heads():
    cases=book['head'][n]
    floor={7:0,8:15,9:23}[n]
    good=[]
    levels=[]
    for M,code,drops in cases:
        matrix(M)
        assert M.bit_count()>=floor
        p=vector(code)
        assert all(0<=x<n and (x==i or adjacent(M,i,x)) for i,x in enumerate(p))
        def red(i,j):return p[i]==j or p[j]==i
        for i,j,k in combinations(V,3):
            if triangle(M,i,j,k):assert not (red(i,j)==red(i,k)==red(j,k))
        level=0
        for mask,tgt,perm in drops:
            matrix(mask)
            assert mask and mask&M==mask
            check_iso(M^mask,good,tgt,perm)
            level=max(level,1+levels[tgt])
        for i,j in pairs:
            if not adjacent(M,i,j) or red(i,j) or p[i]==i or p[j]==j or p[i]==p[j]:continue
            cross=M & (edge(i,p[j])|edge(j,p[i]))
            assert cross
            if (M^cross).bit_count()<floor:continue
            assert any(mask&cross==mask for mask,_,_ in drops)
        good.append(M)
        levels.append(level)
    roots=verify_maps(book['root'][n],good)
    exceptions=0
    for M in book['max'][n]:
        if M.bit_count()<floor:continue
        if exceptional(M):
            exceptions+=1
            for i,j in pairs:
                if adjacent(M,i,j):covers(M^edge(i,j),roots)
        else:
            covers(M,roots)
    print('heads',n,'templates',len(good),'drops',sum(len(row[2]) for row in cases),
          'coverage',len(roots),'depth',max(levels),'special',exceptions)
for n in range(1,10):
    V=range(n)
    pairs=list(combinations(V,2))
    family=book['max'][n]
    for M in family:
        matrix(M)
        assert k4free(M) and maximal(M)
    accepted=verify_maps(book['sat'][n],family)
    visits=0
    old_bits=(n-1)*(n-2)//2
    for M in book['max'][n-1]:
        for neighbours in range(1<<(n-1)):
            sat_walk(M|(neighbours<<old_bits))
    print('saturate',n,'representatives',len(family),'relabellings',len(accepted),'visits',visits)
    if n>=7:verify_heads()
print('Checked all head templates and all coverage steps.')
