"""Small direct checks for WeightedOwners. No asymptotic inputs."""
from itertools import combinations
from math import exp, log
from random import Random

from loaded_forests import conflicts, pairs, safe, subs


def verify(x, edges, weights, lam, beta):
    n = len(x)
    adj = {i: {j for j in x-{i} if frozenset((i, j)) in edges} for i in x}
    degree = max(map(len, adj.values()))
    bound = max(sum(w for p, w in weights.items() if i in p) for i in x)
    codeg = sum((1-exp(-beta*w))*len(adj[i] & adj[j])
                for (i, j), w in weights.items())
    triangles = sum(pairs(q) <= edges for q in combinations(x, 3))
    total = 3*triangles+codeg
    local = sum(1 if p in edges else 1-exp(-beta*weights[p])
                for u in x for p in pairs(adj[u]))
    assert abs(total-local) < 1e-8
    z = mass = loss = 0.
    best = frozenset()
    for a in subs(x):
        if edges & pairs(a):
            continue
        energy = sum(weights[p] for p in pairs(a))
        prob = lam**len(a)*exp(-beta*energy)
        z += prob
        mass += len(a)*prob
        clean = {i for i in a if sum(weights[p] for p in pairs(a) if i in p) <= .5}
        loss += (len(a)-len(clean))*prob
        if len(clean) > len(best):
            best = clean
    m = mass/z
    rhs = (beta*bound+(1+lam)**2*degree)*m/n+2*lam**2*total/n
    assert log(lam*n/((1+lam)*m)) <= rhs+1e-9
    assert loss/z <= n*lam*exp(-beta/2)+1e-9
    assert len(best) >= m-n*lam*exp(-beta/2)-1e-9
    return best


def check_region(x, h, users, cap):
    # Check the second-moment extraction with overlap between shores.
    degree = {v: sum(v in p for p in h) for v in x}
    assert max(degree.values()) <= cap and len(users) <= cap
    counts = {v: sum(frozenset((v, u)) in h for u in users) for v in x}
    top = set(sorted(x, key=counts.get, reverse=True)[:cap])
    order = sum(counts[v] for v in top)
    assert sum(d*d for d in counts.values()) <= 2*len(users)*order
    pool = top | users
    e = len(h & pairs(pool))
    assert order <= 2*e
    threshold = e/(2*cap)
    while pool:
        v = min(pool, key=lambda u: sum(u in p for p in h if p <= pool))
        if sum(v in p for p in h if p <= pool) >= threshold:
            break
        pool.remove(v)
    assert pool


def cover(req):
    if not req:
        return 0
    return 1+min(cover({q for q in req if v not in q}) for v in min(req, key=len))


def original(rng):
    # Two partly overlapping bases. Each owner has two bare blockers
    # and one triangle blocker per base. Shared bare points may also
    # close four-cycles. No candidate edge may spoil a bare contact.
    x = set(range(6))
    bases = [set(range(6, 18)), set(range(14, 26))]
    g = set()
    labels = {}
    for u in x:
        labels[u] = []
        for i, base in enumerate(bases):
            a, b = 26+12*i+2*u, 27+12*i+2*u
            c, d = rng.sample(sorted(t for t in base if t < 26), 2)
            base.update((a, b))
            labels[u].append({a, b, c, d})
            g |= pairs((u, a, b)) | pairs((u, c)) | pairs((u, d))
    for p in sorted(pairs(x), key=sorted):
        u, v = p
        if not set.union(*labels[u]) & set.union(*labels[v]) and rng.random() < .7:
            if not any(pairs(p | q) <= g | {p} for q in pairs(x-p)):
                g.add(p)
    bad = conflicts(x.union(*bases), g)
    h = set()
    for q in bad:
        if q <= x:
            h.add(rng.choice(sorted(pairs(q), key=sorted)))
    k = 3
    weights = {p: sum(len(a & b) for a, b in zip(labels[u], labels[v]))/k
               for p in pairs(x)-h for u, v in [tuple(p)]}
    j = verify(x, h, weights, .7, 3.)
    assert safe(j, bad)
    for i, base in enumerate(bases):
        assert safe(base, bad)
        for u in subs(j):
            # Compute the exact price as a cover of projected cliques.
            req = {q & base for q in bad if q <= base | u}
            assert all(req)
            assert 2*cover(req) >= k*len(u)
    return len(j)


if __name__ == "__main__":
    rng = Random(151)
    for _ in range(300):
        x = set(range(rng.randrange(1, 10)))
        h = {p for p in pairs(x) if rng.random() < .3}
        weights = {p: rng.choice([0, .1, .4, .6, 2]) for p in pairs(x)-h}
        cap = max(1, max(sum(v in p for p in h) for v in x))
        check_region(x, h, set(rng.sample(sorted(x), cap)), cap)
        verify(x, h, weights, 10**rng.uniform(-2, .4), rng.uniform(.1, 10))
    print("300 weighted laws and 60 two-base checks passed,",
          sum(original(rng) for _ in range(60)), "retained owners")
