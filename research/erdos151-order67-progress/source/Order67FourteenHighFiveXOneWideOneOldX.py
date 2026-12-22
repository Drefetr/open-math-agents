"""Zero-allowance sole wide X with one old X, both inner narrows choosing v."""
from collections import Counter
from itertools import combinations, product

from Order67FourteenHighFiveXNoY import edge_assignments, mixed_discarded_lows

ROOT,B,U,W,V=range(5)
X=tuple(range(5))
G=(5,6)
GEN=tuple(range(5,14))
OUTSIDE=GEN[2:]
ALL=tuple(range(14))
TYPES={'A':(3,7),'C':(5,6),'D':(4,6),'R':(2,7),'S':(3,6),'P':(6,5),'Q':(5,5)}
PROFILES=('AA','AC','AD','CR','CC','CD','CS','DD','AP','RP','AQ')
BY_DEGREE={2:'R',3:'A',4:'D',5:'C'}
EXPECTED={
    'AA': (113,2136,2136,20,20),
    'AC': (152,1120,198,0,0),
    'AD': (152,540,540,8,8),
    'CR': (78,0,0,0,0),
    'CC': (39,0,0,0,0),
    'CD': (78,0,0,0,0),
    'CS': (78,0,0,0,0),
    'DD': (39,0,0,0,0),
    'AP': (152,0,0,0,0),
    'RP': (78,0,0,0,0),
    'AQ': (152,0,0,0,0),
}
GEN_PAIRS=tuple(combinations(GEN,2))
GEN_INDEX={pair:(1<<k) for k,pair in enumerate(GEN_PAIRS)}
TRIANGLES=tuple(sum(GEN_INDEX[edge] for edge in combinations(row,2))
                for row in combinations(GEN,3))


def mask(seq):
    return sum(1<<i for i in seq)


def bits(n):
    while n:
        b=n&-n
        yield b.bit_length()-1
        n^=b


def grade(name):
    return sum(TYPES[name])


def dlow(name):
    return 8-TYPES[name][1]


def join(adj,i,j):
    adj[i]|=1<<j
    adj[j]|=1<<i


def low_allowance(adj,s,k,ts):
    if any(adj[i]&s for i in bits(s)):
        return -1
    cross=tuple((adj[i]&s).bit_count() for i in ALL if not (s&1<<i))
    sig=sum(max(0,2-x) for x in cross)
    exc=sum(max(0,x-2) for x in cross)
    d=sum(dlow(t) for t in ts)
    raw=10*k+sum(grade(t) for t in ts)-60
    return min(4-d-sig,raw-exc)


def fixed_shapes(profile):
    # The old generic at the wide mark may be either of its two labels.
    for old_g in G[:1] if profile[0]==profile[1] else G:
        other_g=G[0] if old_g==G[1] else G[1]
        for overlap in range(3):
            pu=OUTSIDE[:2]
            pw=OUTSIDE[2:4] if overlap==0 else (OUTSIDE[0],OUTSIDE[2]) if overlap==1 else pu
            k=set(pu+pw)
            q_options=tuple(sorted(k))+(min(set(OUTSIDE)-k),)
            for qb in q_options:
                j=k|{qb}
                if len(j)>4:
                    continue
                pv=tuple(i for i in OUTSIDE if i not in j)[:2]
                free=tuple(i for i in OUTSIDE if i not in j and i not in pv)
                if profile[other_g-G[0]]=='A':
                    free=free+(other_g,)
                choices=tuple(tuple(sorted(j|set(fill))) for fill in combinations(free,4-len(j)))
                adj=[0]*14
                join(adj,ROOT,B)
                join(adj,ROOT,old_g)
                join(adj,B,qb)
                for mark, olds in ((U,pu),(W,pw),(V,pv)):
                    for w in olds:
                        join(adj,mark,w)
                wide=mask((B,U,W,V)+G)
                for nu,nw in product(choices,repeat=2):
                    su=mask((ROOT,V)+nu)
                    sw=mask((ROOT,V)+nw)
                    fixed={i:'A' for i in nu+nw}
                    fixed.update(zip(G,profile))
                    yield tuple(adj),wide,su,sw,fixed


def complete(shape,profile):
    partial,wide,su,sw,fixed=shape
    supports=(wide,su,sw)
    if any(any(partial[i]&s for i in bits(s)) for s in supports):
        return
    available=0
    incident=[0]*14
    for edge,bit in GEN_INDEX.items():
        i,j=edge
        if partial[i]&partial[j] or any((s&mask(edge)).bit_count()==2 for s in supports):
            continue
        available|=bit
        incident[i]|=bit
        incident[j]|=bit
    targets=[]
    for i in GEN:
        if i in fixed:
            d=TYPES[fixed[i]][0]-partial[i].bit_count()
            targets.append((incident[i],d,d))
        elif partial[i]&mask(X):
            targets.append((incident[i],2-partial[i].bit_count(),5-partial[i].bit_count()))
    max_sigma=4-sum(dlow(t) for t in profile)
    max_excess=sum(grade(t) for t in profile)-20
    for row, lo, hi in ((wide,2-max_sigma,2+max_excess),(su,2,2),(sw,2,2)):
        gen_part=row&mask(GEN)
        for i in ALL:
            if row&1<<i:
                continue
            known=(partial[i]&row).bit_count()
            edges=sum(GEN_INDEX.get(tuple(sorted((i,j))),0)
                      for j in bits(gen_part))&available
            targets.append((edges,max(0,lo-known),hi-known))
    if any(upper<lower or bitset.bit_count()<lower
           for bitset,lower,upper in targets):
        return
    triangles=tuple(t for t in TRIANGLES if t&available==t)
    for chosen in edge_assignments(available,targets,triangles):
        adj=list(partial)
        for k in bits(chosen):
            join(adj,*GEN_PAIRS[k])
        yield tuple(adj)


def available_options(adj,fixed,wide,su,sw):
    typ=fixed|{i:BY_DEGREE[adj[i].bit_count()] for i in OUTSIDE
               if i not in fixed and adj[i].bit_count() in BY_DEGREE}
    out={B:[],V:[]}
    known_rows=(wide,su,sw)
    pure=mask(X)|mask(i for i,t in typ.items() if t in 'AC')
    for mark in out:
        x_parts=((ROOT,U,W),) if mark==V else tuple((ROOT,)+ij for ij in combinations((U,W,V),2))
        for xs in x_parts:
            for gen in combinations(tuple(sorted(typ)),3):
                names=''.join(typ[i] for i in gen)
                if ''.join(sorted(names)) not in ('AAA','AAC','AAD','ACR'):
                    continue
                row=mask(xs+gen)
                if adj[mark]&~row or low_allowance(adj,row,3,names)!=0:
                    continue
                for i,s in zip((ROOT,U,W),known_rows):
                    if (s&1<<mark or row&1<<i) and (row&s&pure).bit_count()>2:
                        break
                else:
                    out[mark].append((row,names,gen))
    return out,typ,pure


def check(profile):
    stats=Counter()
    for shape in fixed_shapes(profile):
        _,wide,su,sw,fixed=shape
        stats['shape']+=1
        for adj in complete(shape,profile):
            stats['graph']+=1
            if low_allowance(adj,wide,4,profile)!=0:
                continue
            stats['wide']+=1
            options,typ,pure=available_options(adj,fixed,wide,su,sw)
            if not all(options.values()):
                continue
            stats['local']+=1
            for r,s in product(options[B],options[V]):
                if (r[0]&1<<V or s[0]&1<<B) and (r[0]&s[0]&pure).bit_count()>2:
                    continue
                rows=(wide,r[0],su,sw,s[0])
                used=0
                for row in rows:
                    used|=row
                used &= mask(GEN)
                if used==mask(GEN):
                    gs9=sum(grade(typ[i])==9 for i in GEN)
                    if gs9<=1:
                        stats['all_used']+=1
                        continue
                chosen=''.join(typ.get(i,'?') if used&1<<i else '?' for i in GEN)
                ways=(None,''.join(sorted(r[1])),None,None,''.join(sorted(s[1])))
                if not mixed_discarded_lows((4,3,2,2,3),ways,chosen,adj,rows):
                    stats['witness']+=1
                    continue
                raise AssertionError((profile,adj,rows,'unexpected discarded-low grouping'))
    observed=tuple(stats[k] for k in ('shape','graph','wide','local','witness'))
    assert observed==EXPECTED[profile] and not stats['all_used'], (profile,observed,stats)
    print(profile,observed,flush=True)


if __name__=='__main__':
    for p in PROFILES:
        check(p)
