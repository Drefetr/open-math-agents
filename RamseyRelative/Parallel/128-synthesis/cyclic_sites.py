"""Small deterministic checks for CyclicSites.md. No first-failure search."""
from itertools import combinations, product
from random import Random

rng = Random(151)


def install(rows, edges):
    adj = [{i ^ 1} for i in range(len(rows))]
    rows = list(rows)
    history = []
    for x, y in edges:
        n = adj[x] | adj[y]
        if x in n or adj[x] & adj[y] or any(adj[t] & n for t in n):
            return None
        z = len(rows)
        adj[x].add(y)
        adj[y].add(x)
        adj.append(n)
        for t in n:
            adj[t].add(z)
        rows.append(rows[x] | rows[y])
        history.append((x, y, z))
    assert all(not (adj[i] & adj[j]) for i in range(len(adj)) for j in adj[i])
    return adj, rows, history


def decode(graph, chosen):
    adj, rows, history = graph
    original = set(chosen)
    chosen = set(chosen)
    for x, y, z in reversed(history):
        if z in chosen:
            chosen.remove(z)
            chosen.add(x if x not in chosen else y)
    assert len(chosen) == len(original) == len({i//2 for i in chosen})
    assert all(i < len(rows)-len(history) for i in chosen)
    assert set().union(*(rows[i] for i in chosen)) <= set().union(*(rows[i] for i in original))


def incidence(q):
    return [(x*q+y, q*q+m*q+b) for x, y, m, b in product(range(q), repeat=4)
            if (m*x+b-y) % q == 0]


def schedules():
    # A six-cycle with alternating early and late edges.
    cycle = [(0,3),(1,4),(2,5),(0,4),(1,5),(2,3)]
    rows = [{i} for i in range(12)]
    assert install(rows, [(2*i,2*j) for i,j in cycle]) is None
    for bits in product(range(2), repeat=12):
        es = [(2*i+bits[2*k],2*j+bits[2*k+1]) for k,(i,j) in enumerate(sorted(cycle))]
        adj, jr, _ = install(rows, es)
        assert all(not jr[i] & jr[j] for i in range(len(adj)) for j in adj[i])
    for q in (2,3,5,7):
        rows = [{i} for i in range(4*q*q)]
        edges = incidence(q)
        assert len(edges) == q**3
        for _ in range(8):
            es = [(2*i+rng.randrange(2),2*j+rng.randrange(2)) for i,j in edges]
            graph = install(rows, es)
            adj, jr, _ = graph
            assert all(not jr[i] & jr[j] for i in range(len(adj)) for j in adj[i])
            for _ in range(20):
                chosen = set()
                for i in rng.sample(range(len(adj)),len(adj)):
                    if not adj[i] & chosen and rng.randrange(3):
                        chosen.add(i)
                decode(graph, chosen)



def overlap_cost():
    points = set(range(7))
    subsets = [set(c) for n in range(8) for c in combinations(points,n)]
    for _ in range(40):
        exterior = [set(e) for e in combinations(points,2) if rng.randrange(4)==0]

        def independent(r):
            return all(not e <= r for e in exterior)

        options = [r for r in subsets if independent(r)]
        rows = []
        for _ in range(8):
            a = rng.choice(options)
            rows.extend([a, rng.choice([b for b in options if not a & b])])
        adj, jr, _ = install(rows, [(2*i,2*j) for i,j in incidence(2)])
        pins = set().union(*(r & jr[j] for i,r in enumerate(jr) for j in adj[i]))
        pairs = [e for e in exterior if not e & pins and any(e <= r for r in jr)]
        price = len(pins) + min(len(z) for z in subsets if all(e & z for e in pairs))
        for z in subsets:
            graph = install([r-z for r in rows], [(2*i,2*j) for i,j in incidence(2)])
            nr = graph[1]
            if all(independent(r) and all(not r & nr[j] for j in adj[i])
                   for i,r in enumerate(nr)):
                assert price == len(z)
                break
        else:
            raise AssertionError("deleting all contacts must work")


def control():
    # q=2. 45 copies suffice by M(8)<=8(8+3)/2 from the Ramsey recurrence.
    g = [set() for _ in range(8)]
    rows = [set() for _ in range(16)]
    opened = set(range(8))

    def fresh():
        g.append(set())
        return len(g)-1

    def link(x,y):
        g[x].add(y)
        g[y].add(x)

    def cycle(i,n):
        tip = fresh()
        vs = [fresh() for _ in range(n)]
        for k,v in enumerate(vs):
            link(v,vs[k-1])
            link(v,i)
            link(v,tip)
            if n == 4:
                rows[2*i+k%2].add(v)
        if n == 5:
            opened.add(tip)
        return vs

    for i in range(8):
        for _ in range(2):
            cycle(i,5)
    for start in (0,4):
        for i,j in combinations(range(start,start+4),2):
            for _ in range(45):
                a,b = cycle(i,4),cycle(j,4)
                for x,y in zip(a,[b[k] for k in (0,2,1,3)]):
                    t = fresh()
                    link(x,y)
                    link(x,t)
                    link(y,t)
    for i,ns in enumerate(g):
        for j in ns:
            if i < j:
                tips = ns & g[j]
                assert tips and all(not g[t] & tips for t in tips)
    for i in range(8):
        for x in g[i]:
            for y in g[x] & g[i]:
                if (g[x] & g[y]) - opened:
                    assert all(len(r & {x,y}) == 1 for r in rows[2*i:2*i+2])
    for i,j in combinations(range(8),2):
        for x,y in product(rows[2*i:2*i+2],rows[2*j:2*j+2]):
            assert any(g[v] & y for v in x) == (i//4 == j//4)
    adj, jr, _ = install(rows, [(2*i,2*j) for i,j in incidence(2)])
    assert len(adj) == len(opened)
    for i,r in enumerate(jr):
        assert not r & opened and all(not g[v] & r for v in r)
        assert all(not jr[j] & r for j in adj[i])
    print("control vertices, opening, sites:", len(g), len(opened), len(adj))


if __name__ == "__main__":
    schedules()
    overlap_cost()
    control()
    print("ordered schedules and reverse decoding passed")
