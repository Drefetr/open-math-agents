"""Zero-allowance sole wide mark and edgeless bare graph on five X."""
import argparse
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product

from Order67FourteenHighFiveXNoY import edge_assignments, mixed_discarded_lows
from Order67TerminalScreen import Projection

ROOT=0
X=tuple(range(5))
U=X[1:]
G=(5,6)
GEN=tuple(range(5,14))
W=GEN[2:]
ALL=tuple(range(14))
TYPES={'A':(3,7),'C':(5,6),'D':(4,6),'R':(2,7),'S':(3,6),'P':(6,5),'Q':(5,5)}
PROFILES=('AA','AC','AD','CR','CC','CD','CS','DD','AP','RP','AQ')
BASE={'A':4,'C':4,'D':-1,'R':-1,'S':-6,'P':0,'Q':-5}
GEN_PAIRS=tuple(combinations(GEN,2))
GEN_INDEX={pair:(1<<k) for k,pair in enumerate(GEN_PAIRS)}
TRIANGLES=tuple(sum(GEN_INDEX[edge] for edge in combinations(row,2))
                for row in combinations(GEN,3))
EXPECTED={
    0: dict(patterns=6,old=14,deck=16059,all_used=79709,charge=32508,graph=308,
            witness=16,grouped=292,retained=5612,incidence=192,terminal=232),
    1: dict(patterns=15,old=36),
    2: dict(patterns=24,old=102),
}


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


def x_choices(narrow):
    widths=(2,)*narrow+(3,)*(4-narrow)
    axes=tuple(tuple(combinations(tuple(j for j in U if i!=j),k-1))
               for i,k in zip(U,widths))
    syms=tuple(a+b for a in permutations(U[:narrow]) for b in permutations(U[narrow:]))
    for peers in product(*axes):
        plan=tuple(mask(row) for row in peers)
        for sym in syms:
            renamed=[0]*4
            for source,chosen in zip(sym,peers):
                renamed[source-1]=mask(sym[i-1] for i in chosen)
            if tuple(renamed)<plan:
                break
        else:
            yield widths,peers


@cache
def old_column_multisets(masks,slots,start,needs):
    if not slots:
        return ((),) if not any(needs) else ()
    if sum(needs)>2*slots:
        return ()
    output=[]
    for i in range(start,len(masks)):
        take=masks[i]
        after=tuple(d-bool(take&1<<u) for u,d in zip(U,needs))
        if min(after)<0 or max(after)>=slots:
            continue
        for right in old_column_multisets(masks,slots-1,i,after):
            output.append((take,)+right)
    return tuple(output)


def old_shapes(peers):
    # Distinct owners of a single old W must omit one another.
    masks=(0,)+tuple(1<<i for i in U)+tuple(mask((i,j)) for i,j in combinations(U,2)
                       if j not in peers[i-1] and i not in peers[j-1])
    for columns in old_column_multisets(masks,len(W),0,(2,)*4):
        yield tuple(frozenset(j for j,owner in zip(W,columns) if owner&1<<i) for i in U)


@cache
def labeled_rows(k):
    names=('AAAA',) if k==2 else ('AAA','AAC','AAD','ACR')
    return tuple((t,tuple(sorted(set(permutations(t))))) for t in names)


def single_rows(i,k,peers,olds):
    chosen=peers[i-1]
    omitted=tuple(j for j in U if j!=i and j not in chosen)
    must=olds[i-1]
    allowed=set(W)-set().union(*(olds[j-1] for j in chosen))
    if k==2:
        must=must.union(*(olds[j-1] for j in omitted))
    if not must<=allowed or len(must)>6-k:
        return ()
    out=[]
    for extra in combinations(tuple(sorted(allowed-must)),6-k-len(must)):
        positives=tuple(sorted(must|set(extra)))
        for text,labels in labeled_rows(k):
            if k==3:
                missing=len(olds[omitted[0]-1]-set(positives))
                if missing>(1 if text=='AAA' else 0):
                    continue
            row=mask((ROOT,)+chosen+positives)
            out.extend((i,row,positives,text,kind) for kind in labels)
    return tuple(out)


def simultaneous(widths,peers,olds):
    options={i:single_rows(i,widths[i-1],peers,olds) for i in U}
    if not all(options.values()):
        return

    def visit(remaining,labels,seen):
        if not remaining:
            yield tuple(sorted(seen)),labels
            return
        i=min(remaining,key=lambda j:len(remaining[j]))
        for choice in remaining[i]:
            _,row,positives,_,kinds=choice
            added=dict(zip(positives,kinds))
            if any(j in labels and labels[j]!=t for j,t in added.items()):
                continue
            known=labels|added
            pure=mask(X)|mask(j for j,t in known.items() if t in 'AC')
            if any((row&1<<j or other&1<<i) and (row&other&pure).bit_count()>2
                   for j,other,*_ in seen):
                continue
            yield from visit({j:rows for j,rows in remaining.items() if j!=i},
                             known,seen+(choice,))
    yield from visit(options,{},())


def high_graphs(profile,widths,olds,choices,fixed):
    partial=[0]*14
    for g in G:
        join(partial,ROOT,g)
    for i,ps in zip(U,olds):
        for p in ps:
            join(partial,i,p)
    rows=(mask(U+G),)+tuple(ch[1] for ch in choices)
    decks=(profile,)+tuple(ch[3] for ch in choices)
    ks=(4,)+widths
    incident=[0]*14
    available=0
    for edge,bit in GEN_INDEX.items():
        i,j=edge
        if partial[i]&partial[j] or any((s&mask(edge)).bit_count()==2 for s in rows):
            continue
        available|=bit
        incident[i]|=bit
        incident[j]|=bit
    targets=[]
    for i,t in fixed.items():
        d=TYPES[t][0]-partial[i].bit_count()
        targets.append((incident[i],d,d))
    for row,k,deck in zip(rows,ks,decks):
        sig=4-sum(dlow(t) for t in deck)
        ex=10*k+sum(grade(t) for t in deck)-60
        gen_part=row&mask(GEN)
        for i in ALL:
            if row&1<<i:
                continue
            known=(partial[i]&row).bit_count()
            edges=sum(GEN_INDEX.get(tuple(sorted((i,j))),0) for j in bits(gen_part))&available
            targets.append((edges,max(0,2-sig-known),2+ex-known))
    if any(upper<lower or bitset.bit_count()<lower for bitset,lower,upper in targets):
        return
    triangles=tuple(t for t in TRIANGLES if t&available==t)
    for chosen in edge_assignments(available,targets,triangles):
        adj=list(partial)
        for k in bits(chosen):
            join(adj,*GEN_PAIRS[k])
        if all(low_allowance(adj,s,k,d)==0 for s,k,d in zip(rows,ks,decks)):
            yield tuple(adj),rows,decks


def retained_fail(adj,rows,fixed,actual):
    gen_cost=sum(BASE[t]+sum(min(4,8-actual[j]) for j in bits(adj[i]) if j in GEN)
                 for i,t in fixed.items())
    unmarked=tuple(i for i in GEN if i not in fixed)
    x_cost=sum(8+sum(8-actual[i] for i in bits(row) if i in GEN)
                 +sum(max(0,2-(adj[i]&row).bit_count()) for i in unmarked)
               for row in rows)
    return gen_cost+x_cost>106


def check(narrow):
    counts=Counter()
    for widths,peers in x_choices(narrow):
        counts['patterns']+=1
        for olds in old_shapes(peers):
            counts['old']+=1
            for choices,labels in simultaneous(widths,peers,olds):
                counts['deck']+=1
                for p in PROFILES:
                    fixed=labels|dict(zip(G,p))
                    if len(fixed)==9:
                        if sum(grade(t)==9 for t in fixed.values())<=1:
                            counts['all_used']+=1
                            continue
                        weighted=40+sum(BASE[t]+dlow(t)*TYPES[t][0] for t in fixed.values())
                        extra=sum(sum(dlow(fixed[j]) for j in gs if j not in olds[i-1])
                                  for i,_,gs,*_ in choices)
                        if weighted+extra>106:
                            counts['charge']+=1
                            continue
                    for adj,rows,decks in high_graphs(p,widths,olds,choices,fixed):
                        counts['graph']+=1
                        typed=''.join(fixed.get(i,'?') for i in GEN)
                        if not mixed_discarded_lows((4,)+widths,(None,)+decks[1:],typed,adj,rows):
                            counts['witness']+=1
                            continue
                        counts['grouped']+=1
                        screen=Projection(adj,(8,)*5+tuple(TYPES[t][1] if t!='?' else -1 for t in typed),rows)
                        # No lower bound on c is needed for an unused grade-eleven label.
                        for i in GEN:
                            if i not in fixed:
                                h=adj[i].bit_count()
                                screen.domains[i]=tuple(c for c in range(8)
                                                        if 6<=h+c<=11 and h+2*c<=17)
                        for actual in screen.labels():
                            if retained_fail(adj,rows,fixed,actual):
                                counts['retained']+=1
                                continue
                            outcome,_=screen.classify(actual,foreign_cover=True)
                            counts[outcome]+=1
                            if outcome=='survives':
                                raise AssertionError((narrow,p,adj,rows,actual))
    assert counts==Counter(EXPECTED[narrow]), (narrow,counts)
    print(narrow,dict(counts),flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('narrow',type=int,choices=range(3),nargs='?')
    args=p.parse_args()
    for n in range(3) if args.narrow is None else (args.narrow,):
        check(n)
