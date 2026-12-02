"""Both-out narrow pair when one zero-allowance wide X has two old X mates."""
from collections import Counter
from itertools import combinations, product

from Order67FourteenHighFiveXNoY import mixed_discarded_lows

ROOT,B,C,D,E=range(5)
X=tuple(range(5))
G=(5,6)
N=(7,8,9,10)
T=(11,12,13)
V=tuple(range(14))
WIDTH3_XS=(ROOT,D,E)
WIDE=tuple((B,C,D,E)+G)
NARROW=tuple((B,C)+N)
TYPES={'A':(3,7),'C':(5,6),'D':(4,6),'R':(2,7),
       'S':(3,6),'Q':(5,5)}
GRADE=lambda t:sum(TYPES[t])
PROFILES=('AA','AC','AD','CR','CC','CD','CS','DD','AQ')
ACTIVE={2:'R',3:'A',4:'D',5:'C'}
EXPECTED = {
    'AA': (3549, 504, 10, 0, 10),
    'AC': (68, 0, 0, 0, 0),
    'AD': (1815, 48, 12, 12, 0),
    'CR': (30, 0, 0, 0, 0),
    'CC': (19, 0, 0, 0, 0),
    'CD': (59, 0, 0, 0, 0),
    'CS': (68, 0, 0, 0, 0),
    'DD': (525, 0, 0, 0, 0),
    'AQ': (68, 0, 0, 0, 0),
}


def mask(xs):
    return sum(1<<i for i in xs)


def bits(n):
    while n:
        b=n&-n
        yield b.bit_length()-1
        n^=b


def add(g,i,j):
    g[i]^=1<<j
    g[j]^=1<<i


def add_row(g,row,ns):
    for j in ns:
        add(g,row,j)


def triangle_free_extensions(g,edges,pos=0):
    if pos==len(edges):
        yield tuple(g)
        return
    u,v=edges[pos]
    yield from triangle_free_extensions(g,edges,pos+1)
    if not g[u]&g[v]:
        add(g,u,v)
        yield from triangle_free_extensions(g,edges,pos+1)
        add(g,u,v)


def column_rows(rows,cols,need_row,need_col):
    if not rows:
        if not any(need_col):
            yield ()
        return
    first,*rest=need_row
    for js in combinations(tuple(k for k,d in enumerate(need_col) if d),first):
        cc=tuple(d-(i in js) for i,d in enumerate(need_col))
        if max(cc)>len(rows)-1:
            continue
        for tail in column_rows(rows[1:],cols,rest,cc):
            yield (tuple(cols[j] for j in js),)+tail


def shapes(profile):
    for overlap, same_q in product(range(3),(False,True)):
        r_d=N[:2]
        r_e=N[2:] if overlap==0 else (N[0],N[2]) if overlap==1 else r_d
        qb,qc=T[0],T[0 if same_q else 1]
        g=[0]*14
        add_row(g,ROOT,(B,C))
        add_row(g,D,r_d)
        add_row(g,E,r_e)
        add(g,B,qb)
        add(g,C,qc)
        for gn in product(tuple(combinations(N,2)),repeat=2):
            if profile[0]==profile[1] and gn[0]>gn[1]:
                continue
            for p,row in zip(G,gn):
                add_row(g,p,row)
            row_need=tuple(3-g[i].bit_count() for i in N)
            if min(row_need)>=0:
                col_need=tuple(2-g[i].bit_count() for i in T)
                for nt in column_rows(N,T,row_need,col_need):
                    for v,row in zip(N,nt):
                        add_row(g,v,row)
                    sizes=tuple(TYPES[t][0]-2 for t in profile)
                    for gt in product(*(tuple(combinations(T,d)) for d in sizes)):
                        if any(g[v]&g[w] for v,row in zip(G,gt) for w in row):
                            continue
                        for v,row in zip(G,gt):
                            add_row(g,v,row)
                        for adj in triangle_free_extensions(g,tuple(combinations(T,2))):
                            yield adj
                        for v,row in zip(G,gt):
                            add_row(g,v,row)
                    for v,row in zip(N,nt):
                        add_row(g,v,row)
            for p,row in zip(G,gn):
                add_row(g,p,row)


def low_allowance(adj,s,k,ts):
    if any(adj[i]&s for i in bits(s)):
        return -1
    cross=tuple((adj[i]&s).bit_count() for i in V if not (s&1<<i))
    sig=sum(max(0,2-x) for x in cross)
    exc=sum(max(0,x-2) for x in cross)
    d=sum(8-TYPES[t][1] for t in ts)
    raw=10*k+sum(GRADE(t) for t in ts)-60
    return min(4-d-sig,raw-exc)


def remaining(adj,profile):
    types={i:t for i,t in zip(G,profile)}|{i:'A' for i in N}
    types.update({i:ACTIVE[adj[i].bit_count()] for i in T if adj[i].bit_count() in ACTIVE})
    opts={mark:[] for mark in (B,C)}
    wide=mask(WIDE)
    narrow=mask(NARROW)
    # The selected positives may not include broad low-good highs, nor old
    # positives of d/e since both are selected here.
    for gg in combinations(tuple(types),3):
        ts=''.join(types[i] for i in gg)
        if ''.join(sorted(ts)) not in ('AAA','AAC','AAD','ACR'):
            continue
        s=mask(WIDTH3_XS+gg)
        if low_allowance(adj,s,3,ts)!=0:
            continue
        pure=mask(X)|mask(i for i in types if types[i] in 'AC')
        if (s&wide&pure).bit_count()>2 or (s&narrow&pure).bit_count()>2:
            continue
        for u in (B,C):
            if adj[u]&~s==0:
                opts[u].append((s,ts,gg))
    return opts,types


def main():
    for p in PROFILES:
        counts=Counter()
        for adj in shapes(p):
            counts['graph']+=1
            if low_allowance(adj,mask(WIDE),4,p)!=0:
                continue
            counts['wide']+=1
            opts,types=remaining(adj,p)
            if not all(opts.values()):
                continue
            counts['local']+=1
            for u,v in product(opts[B],opts[C]):
                use=mask(set(G+N+u[2]+v[2]))
                if use==mask(G+N+T):
                    grades9=sum(GRADE(types[q])==9 for q in G+N+T)
                    if grades9<=1:
                        counts['all_used']+=1
                        continue
                chosen_types=''.join(types.get(i,'?') if use&1<<i else '?' for i in range(5,14))
                rows=(mask(WIDE),u[0],v[0],mask(NARROW),mask(NARROW))
                ways=(p,''.join(sorted(u[1])),''.join(sorted(v[1])),None,None)
                if not mixed_discarded_lows((4,3,3,2,2),ways,chosen_types,adj,rows):
                    counts['witness_fail']+=1
                    continue
                raise AssertionError((p, adj, u, v, 'unexpected discarded-low grouping'))
        observed = tuple(counts[k] for k in ('graph','wide','local','all_used','witness_fail'))
        assert observed == EXPECTED[p], (p, observed, counts)
        print(p, observed, flush=True)


if __name__=='__main__':
    main()
