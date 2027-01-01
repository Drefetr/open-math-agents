"""Checks of FewPairs. Small abstract schedules and direct graph outputs."""
from itertools import combinations, product
from random import Random
from seed_payment import conflicts, subsets
from return_slots import independent, edge

rng = Random(151)


def template(n, schedule):
    rows = [{i} for i in range(n)]
    adj = [set() for _ in rows]
    for i,j in sorted(schedule):
        nb = adj[i] | adj[j]
        assert j not in adj[i] and not (adj[i] & adj[j])
        assert not any(adj[x] & nb for x in nb)
        adj[i].add(j)
        adj[j].add(i)
        for x in nb:
            adj[x].add(len(rows))
        adj.append(nb)
        rows.append({i,j})
    assert all(not (rows[x] & rows[y]) and not (adj[x] & adj[y])
               for x in range(len(rows)) for y in adj[x])
    return rows, {edge(i,j) for i,ns in enumerate(adj) for j in ns}


def square_free(f):
    pairs = [(i,j) for i,j in f]
    return all(i == u or j == v or (i,v) not in f or (u,j) not in f
               for (i,j),(u,v) in combinations(pairs, 2))


def schedules():
    num = 0
    for f in subsets(list(product(range(3), range(3,6)))):
        if not square_free(f):
            continue
        num += 1
        rows, e = template(6, f)
        for s in subsets(range(len(rows))):
            if independent(s,e):
                assert len(set().union(*(rows[x] for x in s))) >= len(s)
    return num


def clipped(q):
    # Prime fields suffice for checking the clipping operation.
    edges = list(product(range(18),range(18,36)))
    kept = []
    for _ in range(20):
        pts = [(rng.randrange(q), rng.randrange(q)) for _ in range(18)]
        lines = [(rng.randrange(q), rng.randrange(q)) for _ in range(18)]
        f = set()
        for i,j in edges:
            x,y = pts[i]
            a,b = lines[j-18]
            if ((a*x+b-y) % q == 0 and pts.count((x,y)) == 1
                    and lines.count((a,b)) == 1):
                f.add((i,j))
        assert square_free(f)
        template(36,f)
        kept.append(len(f))
    assert max(kept) > 0


def choices(nb, edges):
    # Every local omission must retain an isolated endpoint per uncovered edge.
    link = {e for e in edges if e <= nb}
    isolates = nb - set().union(*link)
    for row in subsets(nb):
        single = row - set().union(*(e for e in link if e <= row))
        if isolates <= row and all(e <= row or e & single for e in link):
            yield row, single


def test_host(v, edges, pivots, veto, stats):
    bad = conflicts(v, edges)
    nb = [{y for y in v if edge(x,y) in edges} for x in pivots]
    assert sum(map(len,nb)) == len(set().union(*nb))
    ext = v - set(pivots) - veto
    rows = [a - veto for a in nb]
    schedule = []
    # Use a star and permit the centre choice to vary with its partner.
    for j in range(1,len(nb)):
        cross = [e for e in edges if e & nb[0] and e & nb[j]]
        options = []
        for (a,p),(b,q) in product(choices(nb[0],edges),choices(nb[j],edges)):
            if not veto:
                # Project crossing triangles in either direction and check
                # every cover really repairs the two frozen rows.
                cross_ab = {e for e in cross if e <= a | b}
                mandatory = {e for e in cross_ab if e in bad or e & (p | q)}
                lists = [[e for e in cross_ab if e <= tri] for tri in bad
                         if len(tri) == 3 and tri <= a | b and tri & a and tri & b]
                for picks in product(*lists):
                    for cut in subsets(a | b):
                        if not all(cut & e for e in mandatory | set(picks)):
                            continue
                        rest = (a | b) - cut
                        assert independent(rest, bad)
                        assert not any(e <= rest and e & (p | q) for e in edges)
                        stats[2] += 1
            r = (a | b) - veto
            if independent(r,bad) and not any(e <= r and e & (p | q) for e in edges):
                options.append(r)
        if not veto and not options:
            assert cross
            if len(cross) == 1:
                assert any(e in bad for e in (cross[0],
                           edge(pivots[0],next(iter(cross[0]&nb[0]))),
                           edge(pivots[j],next(iter(cross[0]&nb[j])))))
        if options:
            schedule.append((0,j))
            rows.append(rng.choice(options))
    requests, site_edges = template(len(nb),schedule)
    sites = [("site",i) for i in range(len(rows))]
    out = ext | set(sites)
    installed = {e for e in edges if e <= ext}
    installed.update(edge(sites[i],sites[j]) for i,j in site_edges)
    installed.update(edge(sites[i],y) for i,r in enumerate(rows) for y in r)
    new_bad = conflicts(out, installed)
    cap = max(len(s) for s in subsets(v) if independent(s,bad))
    for s in subsets(out):
        if not independent(s,new_bad):
            continue
        ret = {pivots[j] for i,site in enumerate(sites) if site in s for j in requests[i]}
        assert independent((s & ext) | ret,bad)
        assert len(s) <= len(s & ext)+len(ret) <= cap
    stats[0] += 1
    stats[1] += len(schedule)


if __name__ == "__main__":
    print("abstract schedules:", schedules())
    clipped(11)
    stats = [0,0,0]
    # A centre with contacts a,b in a two-point link and a different
    # bare crossing to each of two leaf bundles forces opposite choices.
    v = set(range(7))
    edges = {edge(*p) for p in [(0,3),(0,4),(3,4),(1,5),(2,6),(3,5),(4,6)]}
    test_host(v,edges,[0,1,2],set(),stats)
    assert stats[1] == 2 and stats[2]
    for _ in range(100):
        v = set(range(8))
        e = {edge(i//2,i+2) for i in range(4)}
        e.update(edge(a,b) for a,b in combinations(range(2,8),2)
                 if rng.random() < .27)
        if any(sum(g <= s for g in e) == 6 for s in subsets(v) if len(s)==4):
            continue
        test_host(v,e,[0,1],set(),stats)
        test_host(v,e,[0,1],{rng.randrange(2,8)},stats)
    print("host outputs, pair sites, projected covers:", *stats)
