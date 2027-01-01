"""Finite local and reverse-peeling checks for TwoSidedPrices."""
from math import log, sqrt, isclose, hypot
from random import Random

rng = Random(151)


def step(p, eta, s, weights):
    # Two disjoint sides with easy independent users and a hard path.
    groups = [list(range(8)), list(range(8, 16))]
    edges = {(i, i+1) for g in groups for i in g[:-1]} | {(0, 8), (6, 12), (7, 16)}
    outcomes = []
    bound = 0
    for users, prob in zip(groups, [p, 1-p]):
        z = sqrt(prob*(1-eta))
        easy = {users[0], users[2]}
        rest = set(users)-easy
        W = sum(weights[i] for i in rest)
        bound += 2*W**2/(s*eta**2)
        classes = []
        while True:
            for i in sorted(rest):
                nbr = {j for j in rest if tuple(sorted((i,j))) in edges}
                if sum(weights[j] for j in nbr) > W/s:
                    classes.append(nbr)
                    rest -= nbr
                    break
            else:
                break
        assert len(classes) <= s
        cases = [(prob*(1-eta), set(users), 1/z)]
        for a, subset in [(0.5, easy), (0.25, rest)] + [(1/(4*s), c) for c in classes]:
            cases.append((prob*eta*a, subset, (1-z)/(prob*eta*a)))
        cases.append((prob*eta*(s-len(classes))/(4*s), set(), 0))
        for q, keep, factor in cases:
            assert keep <= set(users)
            outcomes.append((q, [factor if i in keep else 0 for i in range(16)]+[1]))
        for i in users:
            a = .5 if i in easy else .25 if i in rest else 1/(4*s)
            target = z*log(1/z)+(1-z)*log((1-z)/(prob*eta*a))
            charge = sum(q*f[i]*log(f[i]) for q,f in outcomes if f[i])
            assert isclose(target, charge, abs_tol=1e-10)
    assert isclose(sum(q for q,_ in outcomes), 1)
    for i in range(17):
        assert isclose(sum(q*f[i] for q,f in outcomes), 1)
    delta = 0
    for i,j in edges:
        ratio = sum(q*f[i]*f[j] for q,f in outcomes)
        if i < 8 <= j < 16:
            assert ratio == 0
        delta += weights[i]*weights[j]*(ratio-1)
    assert delta <= bound+1e-8


def peel():
    # Random interleavings using certificates of colourability.
    n, k, threshold = 48, 2, 3
    edges = {(x,y) for x in range(n) for y in range(x) if rng.random() < .33}
    def adj(x,y):
        return (max(x,y), min(x,y)) in edges
    originals = []
    # The reverse accounting alone works for arbitrary graphs.
    for _ in range(14):
        labels = [rng.randrange(6) for _ in range(n)]
        originals.append([{x for x in range(n) if labels[x]==i} for i in range(2)])
    active = {f:[v.copy() for v in pair] for f,pair in enumerate(originals)}
    dropped = {(f,i):[] for f in active for i in range(2)}
    retired = {}
    charged = set()
    users = set(range(n))
    while True:
        moves = []
        for f,pair in active.items():
            for i,S in enumerate(pair):
                col = {}
                for x in sorted(S):
                    if sum(adj(x,y) for y in S)<k:
                        moves.append((1,f,i,x))
                    choices = set(range(k))-{col[y] for y in col if adj(x,y)}
                    if choices:
                        col[x] = min(choices)
                if len(col)==len(S):
                    moves.append((2,f,i,col))
        for x in sorted(users):
            if sum(x in S for pair in active.values() for S in pair)<threshold:
                moves.append((3,x,None,None))
        if not moves:
            break
        op,f,i,x = rng.choice(moves)
        if op == 1:
            active[f][i].remove(x)
            dropped[f,i].append(x)
        elif op == 2:
            retired[f] = (i,x)
            del active[f]
        else:
            users.remove(f)
            for j,pair in active.items():
                for a,S in enumerate(pair):
                    if f in S:
                        S.remove(f)
                        charged.add((j,a,f))
    assert len(charged) <= (threshold-1)*(n-len(users))
    for f,pair in enumerate(originals):
        i,col = retired.get(f, (0,{}))
        for x in reversed(dropped[f,i]):
            col[x] = min(set(range(k))-{col[y] for y in col if adj(x,y)})
        assert all(col[x]!=col[y] for x,y in edges if x in col and y in col)
        assert all((f,i,x) in charged for x in pair[i]-users-set(col))


if __name__ == "__main__":
    for _ in range(100):
        eta = rng.uniform(.02,.4)
        u,v = rng.random()**4, rng.random()**4
        p = max(eta,min(1-eta,u*u/(u*u+v*v)))
        assert sqrt(1-eta)*(u*sqrt(p)+v*sqrt(1-p)) >= (1-eta)*hypot(u,v)-1e-12
        step(p, eta, rng.randint(2,12), [rng.random()**3*9 for _ in range(17)])
        peel()
    print("PASS: 100 biased lotteries, entropy, edge caps and reverse colourings")
