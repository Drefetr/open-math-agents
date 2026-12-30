"""Check neighbourhood implications on eight labels, independently of C."""
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from itertools import permutations
import fourteen as f

V = sorted(f.V)
def strings(n):
    return [''.join(x) for x in combinations(V,n)]

def setup(graph):
    global edges, neighbours, ordinary, moves
    f.setup(graph)
    edges = list(map(set, graph.split()))
    neighbours = {a:{b for b in V if {a,b} in edges} for a in V}
    ordinary = {(p,i) for p in strings(2) for i in f.own(p)}
    moves = [(a,b) for a in V for b in V if a!=b and b not in neighbours[a]]
    joined.cache_clear()

@lru_cache(None)
def joined(k,l):
    p,i=k
    q,j=l
    return min(i,j)>=0 and f.joins(p,q,{i},{j})

def contradiction(exceptions=(), deficits='', link=()):
    possible=ordinary | set(exceptions)
    required=[{(p,i) for i in f.own(p)} for p in f.pairs
              if not any(set(p)<=set(q) for q,i in exceptions)]
    required.extend({k} for k in exceptions)
    # A candidate witness must see the target and every common exterior point.
    tests={}
    for a,b in moves:
        S={k for k in possible if {a,b}<=set(k[0])}
        if any(neighbours[a]&neighbours[b]&set(p) for p,i in S):
            continue
        W={k:{l for l in S if not joined(k,l)} for k in possible if b in k[0]}
        tests[a,b]=S,W

    while True:
        required=[r&possible for r in required]
        if any(not r for r in required):
            return True
        arrows={a:set() for a in V}
        blocked={}
        for (a,b),(S,W) in tests.items():
            common=S&possible
            witnesses={k for k,miss in W.items() if not miss&possible}
            outside={k for k in common if k[1]!=int(b)//2}
            single=(len(common)==1 and any(k in common and exceptions.count(k)==1
                    and (k in link or neighbours[b]&set(k[0])) for k in exceptions))
            if not outside or any(r<=witnesses for r in required) or single:
                arrows[a].add(b)
            else:
                blocked[a,b]=outside,witnesses

        before=len(possible),len(required)
        for a in V:
            cap=1+deficits.count(a)
            def compatible(targets):
                return not any(e<=targets&set(p) for p,i in exceptions if a in p for e in edges)
            if any(compatible(set(t)) for t in combinations(arrows[a],cap+1)):
                return True
            for b in V:
                if (a,b) not in blocked:
                    continue
                if any(compatible(set(t)|{b}) for t in combinations(arrows[a],cap)):
                    outside,witnesses=blocked[a,b]
                    possible-=witnesses
                    if outside not in required:
                        required.append(outside)
        if before==(len(possible),len(required)):
            return False

def owners(p):
    return [i for i in f.own(p) if not set(f.pairs[i])<=set(p)]

def eleven():
    for name,G in [('L',f.L),('M',f.M)]:
        setup(G)
        cases=[((),a) for a in ['']+V]
        cases.extend((((p,i),),'') for p in strings(3) for i in owners(p))
        residual=[case for case in cases if not contradiction(*case)]
        if residual: raise AssertionError(residual)
        print(name,len(cases),'closed')

def placement_a():
    setup(f.A)
    # By reflection choose the pair charged one to be 03.
    cheap03=[('035',1),('036',0)]
    cheap12=[('124',0),('127',1)]
    # All units remaining after the first link point. A star denotes
    # one exterior incidence outside the tops, with no second contact.
    units=[(a,None) for a in V+['*']]
    units.extend((p,i) for p in strings(3) if not set('03')<=set(p)
                 for i in owners(p))
    doubles=[(p,i) for p in strings(4) if not set('03')<=set(p)
             for i in owners(p)]
    doubles.append(('12',-1))
    count=0
    for x in cheap03:
        for items in list(combinations_with_replacement(units,2))+[(d,) for d in doubles]:
            d=''.join(p for p,i in items if i is None and p!='*')
            if '0' in d or '3' in d:
                continue
            others=tuple(k for k in items if k[1] is not None)
            common=[k for k in others if set('12')<=set(k[0])]
            cost=d.count('1')+d.count('2')+sum(2 if i==-1 else 1 for p,i in common)
            if not common and not ('1' in d and '2' in d):
                continue
            link=(x,)
            if cost==1 and len(common[0][0])==3:
                if common[0] not in cheap12:
                    continue
                link+=tuple(common)
            if not contradiction((x,)+others,d,link):
                raise AssertionError((x,items))
            count+=1
    print('A',count,'closed')

def cubic():
    # The six cross graphs between matched pairs are partial matchings.
    models=['01 04 06 15 17 23 24 27 35 36 45 67',
            '01 02 04 13 16 23 25 37 45 47 56 67',
            '01 02 04 13 16 23 27 35 45 47 56 67']
    known=set()
    for p in permutations(f.pairs):
        for bits in product([0,1],repeat=4):
            labels=''.join(s[::-1] if b else s for s,b in zip(p,bits))
            for G in models:
                known.add(frozenset(''.join(sorted(labels[int(i)] for i in e))
                                    for e in G.split()))
    options=[]
    for (a,b),(c,d) in combinations(f.pairs,2):
        options.append([(),(a+c,),(a+d,),(b+c,),(b+d,),(a+c,b+d),(a+d,b+c)])
    found=set()
    for parts in product(*options):
        if sum(map(len,parts))!=8: continue
        g=frozenset(f.pairs+[e for part in parts for e in part])
        if any(sum(a in e for e in g)!=3 for a in V): continue
        if any(a+b in g and a+c in g and b+c in g for a,b,c in combinations(V,3)):continue
        if any(all(not set(e)<=set(t) for e in g) for t in product(*f.pairs)):continue
        found.add(g)
    assert found==known
    print('Cubic labelled links',len(found))
    for G in models:
        setup(G)
        print(G, 'closed' if contradiction() else 'unresolved')

if __name__=='__main__':
    eleven()
    placement_a()
    cubic()
