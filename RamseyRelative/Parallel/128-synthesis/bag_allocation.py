"""Small deterministic checks for BagAllocation. Only the Python standard library."""
from itertools import combinations, product
from random import Random


def subsets(s):
    return [frozenset(t) for i in range(len(s)+1) for t in combinations(s, i)]


def verify(bags, conflicts):
    V = frozenset.union(*bags)
    ids = range(len(bags))
    owners = {v: [i for i in ids if v in bags[i]] for v in V}
    U = frozenset(v for v in V if len(owners[v]) > 1)
    X = [b-U for b in bags]
    sets = subsets(V)
    def safe(F):
        return [s for s in sets if not any(e <= s for e in F)]
    c = max(map(len, safe(set.union(*conflicts))))
    ranks = []
    good = True
    for i in ids:
        assert all(e <= bags[i] for e in conflicts[i])
        local = safe(conflicts[i])
        rank = {a: max(len(s) for s in local if s <= X[i] | (a & bags[i]))
                for a in subsets(U)}
        ranks.append(rank)
        for a in rank:
            for x, y in combinations((U & bags[i])-a, 2):
                q = rank[a]
                if [rank[a|t] for t in ({x}, {y}, {x,y})] != [q+1]*3:
                    continue
                good = False
                # A disconnected projection exists iff a cut separates x,y
                # and every conflict offers a projected edge avoiding that cut.
                def opts(v):
                    return [s for s in local if len(s)==q+1 and s <= X[i]|(a & bags[i])|{v}]
                for l, r in product(opts(x), opts(y)):
                    pairs = [[(u,v) for u in e & (l-r) for v in e & (r-l)]
                             for e in conflicts[i] if e <= l|r]
                    for z in subsets((l^r)-{x,y}):
                        left = z|{x}
                        assert any(all((u in left) != (v in left) for u,v in p)
                                   for p in pairs)
    assert c == max(len(w)+sum(ranks[i][w]-len(w & bags[i]) for i in ids)
                    for w in subsets(U))
    def bill(assignment):
        return sum(ranks[i][frozenset(v for v,j in zip(U,assignment) if j==i)]
                   for i in ids)
    best = min(map(bill, product(*(owners[v] for v in U))))
    assert best >= c and (not good or best == c)
    return c, best, good


def price(bags, caps):
    ids = range(len(bags))
    V = frozenset.union(*bags)
    hall = max(len(V-set().union(*(bags[i] for i in ids if i not in J)))
               -sum(caps[i] for i in J) for J in subsets(ids))
    brute = min(sum(max(0, a.count(i)-caps[i]) for i in ids)
                for a in product(*([i for i in ids if v in bags[i]] for v in V)))
    assert hall == brute


def run():
    for leaves in (False, True):
        bags = [frozenset("xaby"+("cd" if leaves else "")),frozenset("xzy")]
        edges = ["xa","ab","by"]+(["ac","bd"] if leaves else [])
        result = verify(bags,[set(map(frozenset,edges)),set(map(frozenset,["xz","zy"]))])
        assert result == ((4,4,True) if leaves else (2,3,False))
    rng = Random(151)
    counts = {}
    for _ in range(240):
        bags = [frozenset({i}|{v for v in range(3,7) if rng.randrange(3)})
                for i in range(3)]
        V = frozenset.union(*bags)
        edges = {e for b in bags for e in subsets(b) if len(e)==2 and rng.randrange(2)}
        def clique(s):
            return all(frozenset(p) in edges for p in combinations(s,2))
        if any(clique(s) for s in combinations(V,4)):
            continue
        tri = {s for s in subsets(V) if len(s)==3 and clique(s)}
        F = tri | {e for e in edges if not any(e <= t for t in tri)}
        if any(not any(e <= b for b in bags) for e in F):
            continue
        local = [set() for b in bags]
        for e in sorted(F,key=lambda t:sorted(t)):
            choices = [i for i,b in enumerate(bags) if e <= b]
            for i in rng.sample(choices,rng.randint(1,len(choices))):
                local[i].add(e)
        z = {v for v in V if rng.randrange(6)==0}
        c,best,good = verify([b-z for b in bags],
                             [{e for e in f if not e & z} for f in local])
        price(bags,[rng.randrange(5) for b in bags])
        key = (bool(tri),good,best-c)
        counts[key] = counts.get(key,0)+1
    assert any(k[0] and not k[1] for k in counts)
    print("Controls passed. Samples by triangle presence, supermodularity, gap:",counts)


if __name__ == "__main__":
    run()
