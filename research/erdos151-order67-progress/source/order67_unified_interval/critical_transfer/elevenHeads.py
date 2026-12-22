"""Check all four-set demands and write the small input to eleven.cpp."""
from collections import defaultdict
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

def members(mask):
    return [i for i in range(11) if mask >> i & 1]

def graph(c):
    row = [0]*11
    for j in range(11):
        for i in range(j):
            if c >> (j*(j-1)//2+i) & 1:
                row[i] |= 1 << j
                row[j] |= 1 << i
    return row

def tripartite(row):
    for a,b,d in combinations(range(11),3):
        group = row[a] & row[b] & row[d]
        if group.bit_count() < 6:
            continue
        for u,v,w in combinations(members(group),3):
            if (row[u] & row[v] & row[w] & group).bit_count() >= 3:
                return True
    return False

def verify(row, word, f):
    assert len(word)==11 and f.bit_count()==4 and 0<f<2048
    head = [ord(x)-ord("a") if x!="-" else -1 for x in word]
    red = [0]*11
    for i,j in enumerate(head):
        if j>=0:
            assert j<11 and row[i]>>j&1
            red[i] |= 1<<j
            red[j] |= 1<<i
    blue = [v^w for v,w in zip(row,red)]
    for g in red,blue:
        for i,j in combinations(range(11),2):
            if g[i]>>j&1:
                assert not g[i]&g[j]
    for i,j in combinations(range(11),2):
        if not blue[i]>>j&1 or min(head[i],head[j])<0:
            continue
        mask = (1<<i)|(1<<j)|(1<<head[i])|(1<<head[j])
        if mask!=f:
            assert any((row[u]>>v&1) and (mask&row[u]&row[v]) for u,v in combinations(members(mask),2))

src = Path(sys.argv[1]).read_bytes().replace(b'\r\n',b'\n')
assert sha256(src).hexdigest()=='79a3940a54df6b9b96455d74e075d03688181db685a2401d76761e2e09d8ef6e'
demand=defaultdict(dict)
for line in Path('elevenHeads.txt').read_text().splitlines():
    c,f,w = line.split()
    demand[int(c)][int(f)] = w
out = []
checked = 0
for line in src.decode().splitlines():
    tag,c = line.split()
    c=int(c)
    g=graph(c)
    if tripartite(g):
        continue
    words = demand.pop(c,{})
    for f,w in words.items():
        verify(g,w,f)
    checked += len(words)
    out.append(" ".join(map(str,[c,*sorted(words)])))
assert not demand and len(out)==641 and checked==5509
Path(sys.argv[2]).write_text("\n".join(out)+"\n")
print(len(out),"eleven-position graphs and",checked,"four-set demands verified")
