"""Small exact controls for PatternSampling.md. All conflicts are frozen."""
from itertools import combinations, product
from random import Random
from cut_rewiring import conflicts, edge, powers, safe


def check(v, g, rng):
    bad = conflicts(v, g)
    choices = safe(v, g)
    c = max(map(len, choices))
    t = rng.choice([s for s in choices if len(s) == c])
    ind = [s for s in choices if not any(e <= s for e in g)]
    def alpha(u):
        return max(len(i) for i in ind if i <= u)

    rows = {y:[e-{y} for e in bad if y in e and e-{y}<=t] for y in v-t}
    covers = {y:min((p for p in powers(t) if all(f&p for f in row)),key=len)
              for y,row in rows.items()}
    marked = {y:{z for z in p if edge(y,z) not in bad} for y,p in covers.items()}
    m = max(map(len,marked.values()), default=0)
    count = 0
    for limit,r in product((1,3),(2,3)):
        if r**len(t)>3000:
            continue
        heavy = {z for z in t if sum(z in p for p in marked.values())>limit}
        real = {y:p-heavy for y,p in covers.items()}
        edges = [tuple(e) for e in g if e<=v-t]
        overlap = 0
        expectation = 0
        for x,y in edges:
            common = real[x]&real[y]
            assert common <= marked[x]&marked[y]
            overlap += bool(common)
            expectation += r**len(common)
        assert 2*overlap<=len(rows)*m*limit
        # Integrate out private dummy colours exactly.
        mass = pairs = 0
        for colors in product(range(r),repeat=len(t-heavy)):
            colour = dict(zip(t-heavy,colors))
            total = 0
            for i in range(r):
                q = {z for z in colour if colour[z]==i}
                u = {y for y,p in real.items() if p<=q}
                total += alpha(u)
                mass += sum(r**len(real[y]) for y in u)
                pairs += sum(r**(len(real[x])+len(real[y])) for x,y in edges if x in u and y in u)
            assert total<=len(t-heavy)+r*len(heavy)
        outcomes = r**len(t-heavy)
        assert mass==outcomes*r*len(rows)
        assert pairs==outcomes*r*expectation
        assert 2*expectation<=len(rows)*(c+m*limit*(r**m-1))
        count += 1

    for k in (1,2,3):
        load = {z:0 for z in t}
        chosen = {}
        for y,row in rows.items():
            used = set()
            cert = []
            for f in row:
                if f.isdisjoint(used) and all(load[z]<2 for z in f):
                    cert.append(f)
                    used.update(f)
                    if len(cert)==k:
                        break
            if len(cert)==k:
                chosen[y] = used
                for z in used:
                    load[z] += 1
        full = {z for z in t if load[z]==2}
        for y in rows.keys()-chosen.keys():
            left = [f for f in rows[y] if not f&full]
            assert min(len(p) for p in powers(t-full) if all(p&f for f in left))<=2*(k-1)
        for u in powers(chosen):
            if not any(e<=u for e in g) and len(set().union(*(chosen[x] for x in u)))==sum(len(chosen[x]) for x in u):
                assert all(len(p)>=k*len(u) for p in powers(t) if (t-p)|u in choices)
    return count


if __name__ == '__main__':
    rng = Random(151)
    n = 0
    for _ in range(64):
        v = set(range(9))
        g = set()
        for x,y in combinations(v,2):
            common = {z for z in v if edge(x,z) in g and edge(y,z) in g}
            if rng.random()<0.48 and not any(e<=common for e in g):
                g.add(edge(x,y))
        n += check(v,g,rng)
    print('exact colour and overlap checks',n)
