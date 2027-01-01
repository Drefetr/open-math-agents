"""Small independent checks for DistributedAnchors. Standard library only."""
from itertools import product
from random import Random
from record_splits import e, conflicts, rank, safe, subsets, pairs
from recalled_packets import packet

rng = Random(152)


def trials():
    passed = marked = 0
    for _ in range(240):
        # Three independent labels. Groups of sizes 2 and 1 use 2 and 1 anchors.
        v = set(range(8))
        labels = {0, 1, 2}
        ext = v-labels
        edges = set()
        for edge in pairs(sorted(v)):
            if edge <= labels or rng.random() > .49:
                continue
            common = {z for z in v-edge if all(e(z, x) in edges for x in edge)}
            if safe(common, edges):
                edges.add(edge)
        bad = conflicts(v, edges)
        exterior_bound = max(len(s & ext)+2*int({0, 1} <= s)
                             for s in subsets(v) if safe(s, bad))
        # C5 plus K2 gives an independent anchor set of size three.
        template = {e(i, (i+1) % 5) for i in range(5)} | {e(5, 6)}
        rows = {0: [0, 1], 2: [0, 1], 5: [2]}
        parts = {i: [(i, x) for x in rows.get(i, [None])] for i in range(7)}
        out = {a for a in edges if a <= ext}
        for a, b in template:
            out.update(e(x, y) for x in parts[a] for y in parts[b])
        sites = set().union(*parts.values())
        for site in sites:
            _, x = site
            if x is not None:
                out.update(e(site, y) for y in ext if e(x, y) in edges)
        final = conflicts(ext | sites, out)
        assert rank(ext | sites, final) <= exterior_bound+3
        assert len(sites) == 2*2+1+7-3
        marked += any(len(a) == 3 for a in bad)
        passed += 1
    assert marked > 0
    return passed, marked


def paths():
    count = 0
    for size, copies in product((2, 3, 4), (1, 2, 4)):
        for _ in range(12):
            weights = [rng.randrange(6) for _ in range(size)]
            for selected, result in packet(size, copies-1, weights).items():
                cost = len(selected)*copies if len(selected) >= 2 else 0
                assert result == 2*size*copies-cost+sum(weights[x] for x in selected)
                count += 1
    return count


def simultaneous_gain():
    # Four opened packets with two large shores rebuilt. Two pentagons
    # provide four anchors without needing a Ramsey extremizer.
    m = 4
    sizes = [(3, 1), (3, 1), (2, 2), (2, 2)]
    old = 0
    base = 0
    for i, shores in enumerate(sizes):
        r = 2 if i < 2 else 1
        lists = [packet(u, r-1, [1]*u) for u in shores]
        # Complete join on the shores allows labels from at most one.
        old += max(max(x.values())+y[frozenset()] for x, y in (lists, lists[::-1]))
        base += 2*r*m
    assert old == base+4
    # Put one anchor of each group in each pentagon.
    rings = {e(b+i, b+(i+1)%5) for b in (0, 5) for i in range(5)}
    copies = {i: [(i, x) for x in range(3 if i%5 in (0, 2) else 1)] for i in range(10)}
    g = {e(x, y) for i, j in rings for x in copies[i] for y in copies[j]}
    v = set().union(*copies.values())
    assert conflicts(v, g) == g
    assert len(v)-4*m == 2
    # For each selected label trace solve the paths with their actual endpoints
    # removed. The independent choices in the template are checked separately.
    traces = packet(3, 1, [0]*3)
    best = 0
    for a, b in product(subsets(range(3)), repeat=2):
        allowed = {site for site in v if site[0]%5 not in (0, 2)
                   or site[1] in (a if site[0]%5 == 0 else b)}
        # Optimizing over subsets with permission to use a,b gives the true
        # maximum after maximizing over the permissions, by monotonicity.
        value = base-24+traces[a]+traces[b]+rank(allowed, {z for z in g if z <= allowed})
        best = max(best, value)
    assert best == old
    return len(v)-4*m


def waste():
    # Test the isolated inequalities even when the asymptotic margins are absent.
    tested = 0
    for _ in range(500):
        k = rng.randint(2, 5)
        j = k*k
        small = rng.randint(1, 6)
        m = 2*small+rng.randrange(1, 10)
        hs = [0]*j
        for _ in range(j):
            hs[rng.randrange(j)] += 1
        loss = gap = 0
        for i, h in enumerate(hs):
            s = small if i < k else m//2
            u = rng.randint(0, h)
            weights = [u]+[rng.randint(0, u) for _ in range(s-1)]
            weights += [h]+[rng.randint(0, h) for _ in range(m-s-1)]
            r = k if i < k else 1
            assert max(weights) == h
            miss = h*m-sum(weights)
            if h > r and sum(weights[s:]) <= r*(m-s)+j:
                assert miss >= m-s-j
            assert miss >= s*(h-u)
            gap += h-u
            loss += miss
        assert loss >= small*gap
        tested += 1
    return tested


if __name__ == "__main__":
    print("Net gain at unchanged cap:", simultaneous_gain())
    print("Installations and marked hosts:", trials())
    print("Path traces and joint waste tests:", paths(), waste())
