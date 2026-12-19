"""Check extra private-group cross edges by monotone branching. No SAT solver."""
from collections import Counter
from functools import cache
from itertools import combinations
import sys

@cache
def requirements(a, b, d, bare):
    def ind(s):
        return all(not (s>>i&1 and s&x) for i,x in enumerate(d))
    edges = [(i,j,x&y) for i,x in enumerate(a) for j,y in enumerate(b) if ind(x&y)]
    needs = set()
    for r in range(1,1<<len(a)):
        for t in range(1,1<<len(b)):
            n = 8-r.bit_count()-t.bit_count()
            if n>4:
                continue
            masks = [x for h,p in [(r,a),(t,b)] for i,x in enumerate(p) if h>>i&1]
            for sub in combinations(range(8),n):
                s = sum(1<<k for k in sub)
                if (bare and s&3==3) or any(not ind(s&d[i]) for i in sub):
                    continue
                if any(not ind(x&s) for x in masks):
                    continue
                needs.add(tuple((i,j) for i,j,z in edges if r>>i&1 and t>>j&1 and z&s))
    return needs


def test(line):
    a,*parts = line.split('/')
    bare,*base = map(int,a.split()[1:])
    d = tuple(base)
    p = [tuple(map(int,s.split())) for s in parts]
    assert len(d)==8 and sum(len(t)-1 for t in p)==7+bare
    masks = sum(p,())
    ds = [x.bit_count()+sum(y>>i&1 for y in masks) for i,x in enumerate(d)]
    excess = [max(0,x-8) for x in ds]
    def local(i):
        return [14,13,12,10,4][excess[i]]-sum(z for j,z in enumerate(excess) if d[i]>>j&1)
    room = [local(i) for i in range(8)]
    if min(room)<0:
        return 'base'
    clauses = set()
    start = [sum(map(len,p[:i])) for i in range(len(p))]
    for i,j in combinations(range(len(p)),2):
        for need in requirements(p[i],p[j],d,bare):
            clauses.add(tuple((start[i]+x,start[j]+y) for x,y in need))
    adj = [0]*len(masks)
    def solve(todo):
        z = [max(0,x.bit_count()+y.bit_count()-8) for x,y in zip(masks,adj)]
        if sum(z)+sum(excess)>22+2*bare:
            return False
        if any(sum(x for x,m in zip(z,masks) if m>>i&1)>r for i,r in enumerate(room)):
            return False
        for k,cl in enumerate(todo):
            if any(adj[i]>>j&1 for i,j in cl):
                continue
            for i,j in cl:
                shared = adj[i]&adj[j]
                if any(shared>>h&1 and (adj[h]&shared or masks[i]&masks[j]&masks[h])
                       for h in range(len(adj))):
                    continue
                adj[i] |= 1<<j
                adj[j] |= 1<<i
                if solve(todo[k+1:]):
                    return True
                adj[i] ^= 1<<j
                adj[j] ^= 1<<i
            return False
        return True
    return 'live' if solve(sorted(clauses,key=lambda c:(len(c),c))) else 'cross'


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    counts = Counter()
    for line in sys.stdin:
        if line.startswith('R '):
            reason = test(line)
            counts[int(line[2]),reason] += 1
            if reason=='live':
                print(line.strip())
        else:
            print(line.strip())
    print(counts)
    assert not sum(v for (_,s),v in counts.items() if s=='live')
