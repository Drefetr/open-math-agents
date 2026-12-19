"""Adjacent lights in an individual critical witness. Run with assertions enabled."""
import csv
import sys
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")
root = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(root/'critical_transfer/triangle_extension'),
                str(root/'by_high/H36'), str(root/'critical_transfer/round3')]
import Check as C
import Drop11 as D
from Seeds import P

@cache
def projections(edges, k):
    ones = [sum(1<<a for a in range(128) if a>>i&1) for i in range(7)]
    states = [(1<<128)-1]
    for i,j in edges:
        states = ([s & (ones[i]|ones[j]) for s in states] +
                  [s & ~(ones[i]&ones[j]) for s in states])
    families = defaultdict(list)
    for word,s in enumerate(states):
        assert s
        families[frozenset(a % (1<<k) for a in C.bits(s))].append(word)
    return families

def sides(links,k):
    for g in links:
        for i,N in enumerate(g):
            if len(N)!=k:
                continue
            for p in permutations(N):
                order = list(p)+sorted(set(range(8))-N-{i})
                edges = tuple((a,b) for a,b in combinations(range(7),2)
                              if order[b] in g[order[a]])
                yield edges, projections(edges,k)

@cache
def paths(edges,words):
    return [set(a+b) for i,a in enumerate(edges) for j,b in enumerate(edges[:i])
            if len(set(a+b))==3 and all((w>>i^w>>j)&1 for w in words)]

def test_pair(links,k):
    cases = list(sides(links,k))
    mask = (1<<k)-1
    def blocked(A,B):
        return all((a&b) and (a|b)!=mask for a in A for b in B)
    trimmed = [(e,{a:w for a,w in F.items() if any(blocked(a,[b]) for b in range(mask+1))})
               for e,F in cases]
    count = exceptional = 0
    shapes = set()
    universe = set(range(k)) | set(range(10+k,17)) | set(range(20+k,27))
    for (e,A),(g,B) in product(trimmed,repeat=2):
        pairs = [(a,b) for a,b in product(A,B) if blocked(a,b)]
        if not pairs:
            continue
        count += 1
        forced = []
        known = set()
        for side,(edges,F) in enumerate(((e,A),(g,B))):
            def rename(S):
                return frozenset(i if i<k else i+10*(side+1) for i in S)
            words = tuple(sorted({w for pair in pairs for w in F[pair[side]]}))
            forced.extend(map(rename, paths(edges,words)))
            known.update(map(rename,edges))
        assert forced
        common = universe.intersection(*forced)
        assert len(common)<=1 and common<=set(range(k))
        exceptional += bool(common)
        # All deficient vertices except at most one lie on the first path.
        first = sorted(forced[0])
        for bits,z in product(range(8),[None]+sorted(universe-forced[0])):
            S = {first[i] for i in C.bits(bits)}
            if z is not None:
                S.add(z)
            if not S or any(a//10==b//10!=0 and {a,b} in known for a,b in combinations(S,2)):
                continue
            def possible(a,b):
                return {a//10,b//10}=={1,2} or {a,b} in known
            for T in forced:
                if len(S-T)>1 or (S-T and not any(possible(a,b) for a in S-T for b in S&T)):
                    break
            else:
                shapes.add(tuple(sorted(i//10 for i in S)))
    allowed = {(1,2)} if k==2 else {(0,),(0,1),(0,2),(1,2),(0,1,2)}
    assert shapes==allowed
    print('common, sides, ordered pairs, blocked, nonempty intersection, nonempty shapes',
          k,len(cases),len(cases)**2,count,exceptional,sorted(shapes))

prices = [
    (0,)*10,
    (-113333,8889,0,0,0,0,0,8889,0,0),
    (-45000,6250,-14583,3750,0,0,6250,17083,0,0),
    (-146834,13594,-6704,0,10801,1304,0,26350,652,21601),
    (-170134,19927,-5073,0,12198,5637,0,25601,2841,28017),
    (-141033,18921,2128,2128,5699,7827,3723,14666,0,17933),
    (-114085,5117,-14460,0,11643,5728,0,19014,9953,24695)]

def ten(seed):
    rows = D.columns(seed)
    bounds = []
    for h,Z in enumerate(prices):
        assert min(Z[3:])>=0
        r = 10-h
        best = [-10**9]*2
        for d,l,p,a,c,b in rows:
            light = d==8
            if p+(not light)>h or l+light>r or (light and a):
                continue
            k = l+p
            v = 2*k*k-2*(a+c+b)-10*k
            if light:
                charges = (p,c,2*b,v,(2*l-r)*l-2*a,0,0,(2*p-h)*l-c,l*p-r*p-c,p*p)
            else:
                charges = (-l,-2*a,-c,v,0,(2*p-h)*p-2*b,(2*l-r)*p-c,0,l*l,l*p-h*l-c)
            score = 100000*(k-2*(d-8))-sum(x*y for x,y in zip(Z,charges))
            best[light] = max(best[light],score)
        bounds.append(r*best[1]+h*best[0])
    assert max(bounds)<5400000
    print('ten-set scaled bounds',bounds)

def arithmetic():
    def gap(M,k,R,caps):
        return 1524*(2*M-240-8*k+2*R)+max(C.best(t) for t in permutations(caps))-760*(27-k)-312
    gaps = [gap(133,k,R,(k-1,)*3) for k,R in enumerate((7,10,14,18,22,26),5)]
    gaps += [gap(133,4,4,(3,3,2)),gap(133,3,1,(2,2,2)),gap(133,3,2,(1,1,1)),
             gap(132,3,2,(2,2,2)),gap(131,2,1,(1,0,0))]
    assert max(gaps)<0
    print('exclusion gaps',gaps)

def audit():
    def read(name):
        with (root/'by_high/H37'/name).open() as f:
            for row in list(csv.reader(f))[1:]:
                yield tuple(map(int,row[:6])),int(row[6]),row[-1]
    removed = defaultdict(list)
    for key,m,cert in read('Removals.csv'):
        removed[key].append((m,cert))
    records,pairs = Counter(),Counter()
    for key,m,_ in read('Transfer.csv'):
        U,I = [120+key[i]//2 for i in (2,4)]
        matches = [(b,c) for b,c in removed[key] if b&m]
        assert len(matches)==1 and matches[0][0]==m
        label = U,I,matches[0][1]
        records[label]+=1
        pairs[label]+=m.bit_count()
    assert (sum(records.values()),sum(pairs.values()))==(23,162)
    for label in sorted(records):
        print(*label,records[label],pairs[label])

if __name__=='__main__':
    links = [g for g in P.links() if len(g)==8]
    assert len(links)==7
    for k in (2,3):
        test_pair(links,k)
    arithmetic()
    audit()
    if len(sys.argv)>1:
        ten(Path(sys.argv[1]))
    else:
        with D.tempfile.TemporaryDirectory() as tmp:
            seed = Path(tmp)/'seeds'
            D.subprocess.run([sys.executable,'-B',str(D.SEEDS),str(seed)],check=True)
            ten(seed)
