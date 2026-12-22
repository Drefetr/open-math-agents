"""Python 3.10+. Run with assertions enabled.
Data from https://users.cecs.anu.edu.au/~bdm/data/ramsey.html
Files r34_8.g6, r35_12.g6, r35_13.g6, r36_17.g6 (graph6).
Completeness up to isomorphism is an external input.
"""
from itertools import combinations as C
if not __debug__:
    raise RuntimeError("Run without -O")
DATA = {8: ['G@hZCc', 'G`_gqK', 'GsOiho'], 12: ['K?CkQMp[cgL@', 'K?GTa\\cUDGrC', 'K?_YPMQoPokc', 'K@AAHWYoYwTO', 'KQ`?pMCQ?bcU', 'K`?CGtDIkwL_', 'K``@OkcEICoL', 'K`aAAGUEpRDo', 'K`aAIOiDWsCh', 'KoCIHaO@XDHB', 'Ks_GagjLASko', 'Ks_HIGZKQSm_'], 13: ['Ls`?XGRQR@B`Kc'], 17: ['P??GaOo`XMGsIcT?pSLaGuA?', 'P?C?I_h`SDEQQcLAh`dU?tG?', 'P@oGQA?`ACcdCtDYC]Ah?goC', 'PG?OSAKccKGiGwJSI[@oWUA_', 'PGD?OkeO_WAEGQobP_s`cgU?', 'Ps`A?WIDGeCdGsQEKK?oLL_O', 'Ps`A?_KChFCiBoQSKCOoXL_O']}

def decode(line):
    n = ord(line[0])-63
    g = [0]*n
    pos = 0
    for i in range(n):
        for j in range(i):
            if (ord(line[1+pos//6])-63) >> (5-pos%6) & 1:
                g[i] |= 1<<j
                g[j] |= 1<<i
            pos += 1
    return g

def independent(g,k):
    for subset in C(range(len(g)),k):
        mask = sum(1<<i for i in subset)
        if all(not (g[i]&mask) for i in subset):
            yield mask

def extensions(g,h,r):
    # Each new vertex has an independent neighbourhood inside W.
    n = len(g)
    lower = n+r-{3:9,4:14,5:18}[h]
    sets = [list(independent(g,k)) for k in range(h+2)]
    assert not sets[h+1]
    capacity = [h+1-row.bit_count() for row in g]
    candidates = [(m,[i for i in range(n) if m>>i&1])
                  for k in range(max(0,lower),h+1) for m in sets[k]]
    def visit(P,start):
        if len(P)==r:
            yield P
            return
        for index in range(start,len(candidates)):
            mask,vertices = candidates[index]
            if any(capacity[i]<=0 for i in vertices):
                continue
            # A forbidden independent set containing the new vertex,
            # l earlier new vertices, and h+1-l old vertices.
            def obstruction():
                for l in range(1,len(P)+1):
                    for sub in C(P,l):
                        union = mask
                        for x in sub:
                            union |= x
                        if any(not (x&union) for x in sets[h+1-l]):
                            return True
                return False
            if obstruction():
                continue
            for i in vertices:
                capacity[i] -= 1
            yield from visit(P+(mask,),index)  # repeats allowed
            for i in vertices:
                capacity[i] += 1
    return list(visit((),0))

def append_vertex(g,mask):
    return [row | (((mask>>i)&1)<<len(g)) for i,row in enumerate(g)]+[mask]

def compatible(g,h,P,Q):
    graph = g
    for p in P:
        graph = append_vertex(graph,p)
    for q in Q:
        extra = sum(1<<(len(g)+i) for i,p in enumerate(P) if not p&q)
        graph = append_vertex(graph,q|extra)
    return next(independent(graph,h+3),None) is None

def run():
    for n,h,count,r,maxgroups in [(8,3,3,4,1),(12,4,12,4,2),
                                   (13,4,1,3,0),(17,5,7,4,1)]:
        assert len(DATA[n])==count
        totals = []
        for line in DATA[n]:
            g = decode(line)
            assert len(g)==n
            assert all(not (g[i]&g[j]) for i,j in C(range(n),2) if g[i]>>j&1)
            options = extensions(g,h,r)
            totals.append(len(options))
            if not options:
                continue
            assert maxgroups>0
            if r<5:
                assert not extensions(g,h,5)
            links = [set() for _ in options]
            for i,P in enumerate(options):
                for j,Q in enumerate(options[:i+1]):
                    if compatible(g,h,P,Q):
                        assert i!=j and maxgroups>=2
                        links[i].add(j)
                        links[j].add(i)
            assert all(not links[i]&links[j] for i,row in enumerate(links) for j in row)
        print(n,totals,flush=True)

if __name__=='__main__':
    run()
