"""Finite checks of WeightedAnswers. No Ramsey table."""
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random
from record_splits import conflicts, pairs, e, rank, safe, subsets

rng = Random(151)


def forests():
    # Sum over all random choices of arrows at a stuck set.
    checked = 0
    for r in (2, 3):
        v = set(range(2*r))
        edges = [f for f in pairs(v) if len({i//2 for i in f})==2]
        for _ in range(4):
            c = {f: Q(rng.randint(1,5),2*(r-1)) for f in edges}
            c = {f:min(w,Q(1)) for f,w in c.items()}
            nbr = {x:[y for y in sorted(v-{x}) if e(x,y) in c] for x in v}
            deg = {x:sum(c[e(x,y)] for y in nbr[x]) for x in v}
            assert min(deg.values()) >= 1
            total = Q()
            for choices in product(*(nbr[x] for x in sorted(v))):
                prob = Q(1)
                parts = {x:x for x in v}
                for x,y in enumerate(choices):
                    prob *= c[e(x,y)]/deg[x]
                    a,b = parts[x],parts[y]
                    parts = {z:(a if j==b else j) for z,j in parts.items()}
                assert len(set(parts.values()))<=r
                total += prob
                checked += 1
            assert total==1
            bound = Q()
            for tree in combinations(edges,r):
                parts = {x:x for x in v}
                term = Q(1)
                for x,y in tree:
                    a,b = parts[x],parts[y]
                    if a==b:
                        break
                    term *= 2*c[e(x,y)]
                    parts = {z:(a if j==b else j) for z,j in parts.items()}
                else:
                    bound += term
            assert bound>=1
    return checked


def thinning():
    successes = stuck = changes = 0
    for _ in range(200):
        r = rng.randrange(2, 7)
        bins = {i:set(range(6*i,6*i+6)) for i in range(2*r)}
        w = {x:Q(rng.randint(2,5),6) for x in range(12*r)}
        prob = rng.uniform(.001,.05)
        f = {p for p in pairs(range(12*r))
             if len({x//6 for x in p})>1 and rng.random()<prob}
        cost = {e(i,j):min(1,sum(max(w[x],w[y]) for x in bins[i]
                                  for y in bins[j] if e(x,y) in f))
                for i,j in pairs(bins)}
        active = set(bins)
        kept = set()
        while active:
            candidates = [x for x in active if
                          sum(cost[e(x,y)] for y in active if x//2!=y//2)<1]
            if not candidates:
                assert len(active)>=4
                stuck += 1
                break
            x = rng.choice(candidates)
            active -= {x,x^1}
            future = set().union(*(bins[i] for i in active))
            retain = {i for i in bins[x] if not any(e(i,j) in f for j in future)}
            assert sum(w[i] for i in retain)>=1
            changes += int(retain != bins[x])
            kept |= retain
            assert safe(kept,f)
        else:
            assert sum(w[i] for i in kept)>=r
            successes += 1
    assert min(successes,stuck,changes)
    return successes,stuck,changes


def control(m,b,f):
    # Effective independent size by explicit bank selections and path ranks.
    x = set(range(m))
    bank = [frozenset(g) for g in combinations(x,b) for _ in range(b-1)]
    edges = {e(i,j) for i,j in combinations(range(len(bank)),2) if bank[i]!=bank[j]}
    # Verify each path contribution under every boundary choice.
    path = {e(i,i+1) for i in range(3)}
    assert conflicts(set(range(4)),path)==path
    for s in subsets({0,3}):
        assert max(len(a) for a in subsets({1,2}) if safe(a|s,path))==int(len(s)<2)
    checks = 0
    for lost in subsets(x):
        eligible = {i for i,g in enumerate(bank) if g<=lost}
        reward = max(len(s)-sum(p<=s for p in edges) for s in subsets(eligible))
        assert reward==(b-1)*int(len(lost)>=b)
        for missed in subsets(lost):
            # Extra deleted matching endpoints cost one per fully missed edge.
            deficit = len(lost)-reward+sum(p<=missed for p in f)
            assert b*deficit>=len(missed)
            if missed==lost and len(lost)==b and safe(lost,f):
                assert deficit==1
            checks += 1
    return checks


if __name__ == "__main__":
    print("arrow outcomes",forests())
    print("completed, stalled, pruned bins",thinning())
    print("control checks",control(6,2,{e(0,1),e(2,3),e(4,5)})+
          control(4,3,{e(0,1)}))
