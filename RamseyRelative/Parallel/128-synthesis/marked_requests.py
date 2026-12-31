"""Local checks for MarkedRequests.md. Run with assertions enabled."""
from itertools import combinations
from random import Random
from cut_rewiring import edge, conflicts, powers, safe


def inside(g, v):
    return {e for e in g if e <= v}


def triangle_free(v, g):
    return not any(len(inside(g, set(t))) == 3 for t in combinations(v, 3))


def tau(g):
    return min(len(x) for x in powers(set().union(*g)) if all(x & e for e in g))


def marked(v, g):
    return len(g) - sum(len(e) == 2 for e in conflicts(v, g))


def beta(v, g, budget):
    best = len(v)
    for cut in powers(v):
        if len(cut) > budget:
            continue
        rem = set(v-cut)
        total = 0
        while rem:
            root = rem.pop()
            colors = {root: 0}
            stack = [root]
            odd = False
            while stack:
                a = stack.pop()
                for b in v-cut:
                    if edge(a,b) not in g:
                        continue
                    if b in colors:
                        odd |= colors[b] == colors[a]
                    else:
                        rem.remove(b)
                        colors[b] = 1-colors[a]
                        stack.append(b)
            if odd:
                total += len(colors)
        best = min(best, total)
    return best


def inspect(v, g, counts):
    hub, site = -1, -2
    h = g | {edge(hub, x) for x in v}
    old = set(safe(v | {hub}, h))
    isolated = v - set().union(*g)
    prices = []
    for j in powers(v):
        if not isolated <= j:
            continue
        p = set().union(*inside(g, j))
        o = v-j
        d = max(tau(inside(g, o | s)) for s in powers(p) if not inside(g, s))
        f = inside(g, o | p) - inside(g, p)
        common = tau(f)
        assert d <= common
        if d < 3:
            assert common <= [0, 2, 5][d]
        assert (d <= 1) == all(inside(g, (a | b) & p)
                                for a, b in combinations(f, 2) if not a & b)
        extended = h | {edge(site, x) for x in j}
        assert marked(v | {hub,site}, extended) == marked(v | {hub}, h)+len(p)
        with_site = [s-{site} for s in safe(v | {hub,site}, extended) if site in s]
        actual = []
        for t in with_site:
            assert t in old
            if hub not in t:
                actual.append(min(len(x) for x in powers(t) if (t-x)|{hub} in old))
        assert max(actual) == d
        prices.append((d,len(p)))
        counts[0] += 1
        counts[1] += bool(inside(g, o))
        counts[2] += common > d
    for d, m in enumerate([0, 2, 5]):
        cost = min(c for a,c in prices if a <= d)
        assert beta(v,g,m) <= cost <= beta(v,g,d)
        if d == 1:
            assert (cost == 0) == (beta(v,g,1) == 0)


def control(m, d, q):
    # Costs are computed on the terminal matching after identifying the row.
    # No search over subsets of the blown-up core.
    groups = [set(range(i*m*m, (i+1)*m*m)) for i in range(5)]
    core = set().union(*groups)
    g = {edge(x,y) for i in range(5) for x in groups[i] for y in groups[i-1]}
    terms = set(range(len(core), len(core)+m))
    g |= {edge(x+len(core), y+len(core)) for x,y in q}
    row = core | terms
    private = set()
    t = len(row)+m
    for i,x in enumerate(sorted(terms)):
        g |= {edge(x,y) for y in range(i*m, i*m+m)}
        y = x+m
        private.add(y)
        g.add(edge(x,y))
        leaves = set(range(2*m+len(core)+t*i, 2*m+len(core)+t*(i+1)))
        g |= {edge(y,w) for w in leaves}
        row |= leaves
    p = set().union(*inside(g, row))
    assert p == core | terms
    f = inside(g, p | private) - inside(g,p)
    assert len(f) == tau(f) == m
    assert max(tau(inside(f, private | s)) for s in powers(terms) if not inside(g,s)) == d
    adj = {x:set() for x in row | private}
    for x,y in g:
        adj[x].add(y)
        adj[y].add(x)
    assert all(not adj[x] & adj[y] for x,y in g)


def joint_checks(rng):
    v = set(range(8))
    count = overlap = 0
    for _ in range(180):
        g = {edge(x,y) for x,y in combinations(v,2) if rng.random() < .36}
        if any(len(inside(g,set(t))) == 6 for t in combinations(v,4)):
            continue
        a = set(rng.sample(sorted(v), 2))
        if inside(g,a):
            continue
        rows, prices = [], []
        for x in a:
            n = {w for w in v if edge(x,w) in g}
            link = inside(g,n)
            row = (n-set().union(*link)) | {w for w in n if rng.randrange(4)}
            p = set().union(*inside(g,row))
            prices.append(max(tau(inside(link, (n-row)|s))
                              for s in powers(p) if not inside(g,s)))
            rows.append(row)
        row = set.union(*rows)
        if not triangle_free(row, g) or inside(bare_edges(v,g),row):
            continue
        used = set().union(*inside(g,row))
        if any((r-set().union(*inside(g,r))) & used for r in rows):
            continue
        new = g | {edge(-1,x) for x in row}
        assert marked(v|{-1},new) == marked(v,g)+len(used)
        old = set(safe(v,g))
        for t in safe(v|{-1},new):
            if -1 not in t:
                continue
            s = t-{-1}
            assert s in old
            assert max(len(w|a) for w in powers(s) if w|a in old) >= (
                len(s)-sum(max(0,d-1) for d in prices))
        count += 1
        overlap += bool(set.intersection(*rows))
    assert count and overlap
    print('Joint host checks, including overlaps:', count, overlap)


def bare_edges(v, g):
    return {e for e in conflicts(v,g) if len(e) == 2}


def main():
    counts = [0,0,0]
    rng = Random(151)
    for _ in range(60):
        v = set(range(6))
        g = set()
        for x,y in combinations(v,2):
            if rng.random() < .45 and triangle_free(v, g | {edge(x,y)}):
                g.add(edge(x,y))
        inspect(v,g,counts)
    inspect(set(range(5)), {edge(x,(x+1)%5) for x in range(5)}, counts)
    control(2,1,{edge(0,1)})
    control(5,2,{edge(x,(x+1)%5) for x in range(5)})
    joint_checks(rng)
    assert all(counts)
    print('Rows, rows with omitted edges, strict common gaps:', counts)
    print('Both sharp matching constructions passed')


if __name__ == '__main__':
    main()
