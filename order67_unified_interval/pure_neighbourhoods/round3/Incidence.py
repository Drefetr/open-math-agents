"""Shared Hall columns and outside-pair checks. Run with Python 3.10+."""
import csv
import sys
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]/'hall'))
from Order67OverlapHall import EXAMPLES, graph, safe


def bits(mask):
    while mask:
        unit=mask & -mask
        yield unit.bit_length()-1
        mask ^= unit


def mask(vertices):
    return sum(1<<v for v in vertices)


def unions(columns):
    out=[0]
    for col in columns:
        out += [col | old for old in out]
    return out


def matching(neighbourhood, closed):
    # Positions 67,... are private to this centre.
    slots=neighbourhood | (((1<<(13-neighbourhood.bit_count()))-1)<<67)
    owner={}
    def place(i,seen):
        choices=slots & (closed[i] | (-1<<67))
        for j in bits(choices):
            if j not in seen:
                seen.add(j)
                if j not in owner or place(owner[j],seen):
                    owner[j]=i
                    return True
        return False
    return all(place(i,set()) for i in range(len(closed)))


def check(G,S,minimum=74):
    """G is the full ambient adjacency list of sets. S is the ordered six.
    Yield each failing (centre, S mask, outside tuple, safe 14 mask).
    Only called on simple K4-free graphs. Degree cutoff can be lowered for controls.
    """
    if len(G)!=67 or len(set(S))!=6 or len(S)!=6 or sum(len(G[v]) for v in S)<minimum:
        raise ValueError('six roots and the requested combined weight are required')
    for v,nb in enumerate(G):
        if v in nb or len(nb)>13 or any(v not in G[x] for x in nb):
            raise ValueError('invalid adjacency')
        if not safe(G,nb):
            raise ValueError('unsafe neighbourhood')
    P={v for v,nb in enumerate(G) if all(not (nb & G[x]) for x in nb)}
    if not set(S)<=P or any(len(G[x])<10 or G[x]&set(S) for x in S):
        raise ValueError('roots must be independent pure contributors')
    N=[mask(row) for row in G]
    closed=[row|(1<<i) for i,row in enumerate(N)]
    cols=[closed[x] for x in S]
    hit=unions(cols)
    roots=unions([1<<x for x in S])
    extra=sorted(P-set(S))
    # A pair can be independent even if its members touch some roots.
    # Include T=0 and every compatible T. Single additions are tested too.
    probes=[()]+[(x,) for x in extra]+[(x,y) for x,y in combinations(extra,2) if y not in G[x]]
    for v,nb in enumerate(N):
        base=[nb & ~row for row in hit]
        slack=[13-i.bit_count()-row.bit_count() for i,row in enumerate(base)]
        assert matching(nb,cols)==(min(slack)>=0)
        for pair in probes:
            removed=0
            for x in pair:
                removed |= closed[x]
            for i in range(int(not pair),64):
                if removed & roots[i] or slack[i]>=len(pair):
                    continue
                if (base[i] & removed).bit_count()+slack[i]>=len(pair):
                    continue
                Y=roots[i] | mask(pair) | (base[i] & ~removed)
                witness=list(bits(Y))[:14]
                assert len(witness)==14 and safe(G,set(witness))
                yield v,i,pair,mask(witness)


def passing_control(G):
    # Pick a six passing at all 67 centres, without using pair outcomes.
    N=[mask(row) for row in G]
    closed=[v | (1<<i) for i,v in enumerate(N)]
    def extend(S,pool,hit):
        if len(S)==6:
            return S
        while pool.bit_count()>=6-len(S):
            x=(pool & -pool).bit_length()-1
            pool ^= 1<<x
            new=[z | closed[x] for z in hit]
            if all(all((nb & ~z).bit_count()<=12-i.bit_count() for nb in N)
                   for i,z in enumerate(new)):
                value=extend(S+(x,),pool & ~closed[x],hit+new)
                if value:
                    return value
    return extend((),mask(range(24,67)),[0])


def heavy_control():
    # A deliberately partial example on Z/67. No claim of diameter or criticality.
    G=[{(i+sign*x)%67 for x in (6,8,9,19,26,31) for sign in (-1,1)}
       for i in range(67)]
    for i in (0,1):
        G[i].add(21+i)
        G[21+i].add(i)
    return G,(0,1,2,12,13,14)


def replay(target):
    with open(target,'w',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow('example six weight centre rootMask extras safeMask'.split())
        models=[graph(data) for data in EXAMPLES]
        inputs=[(G,passing_control(G)) for G in models]+[heavy_control()]
        for index,(G,S) in enumerate(inputs,1):
            weight=sum(len(G[x]) for x in S)
            rows=list(check(G,S,66) if index<=2 else check(G,S))
            assert rows and all(pair for _,_,pair,_ in rows)
            counts=[sum(len(pair)==k and bool(i)==joint for _,i,pair,_ in rows)
                    for k in (1,2) for joint in (False,True)]
            assert counts[2]>0
            print('model',index,S,'weight',weight,'passed',67*63,'outside failures',counts)
            # One independently checkable witness of each failing kind per centre.
            seen=set()
            for v,i,pair,Y in rows:
                key=v,len(pair),bool(i)
                if key not in seen:
                    w.writerow([index,' '.join(map(str,S)),weight,v,i,' '.join(map(str,pair)),hex(Y)])
                    seen.add(key)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    replay(sys.argv[1] if len(sys.argv)>1 else HERE/'Incidence.csv')
