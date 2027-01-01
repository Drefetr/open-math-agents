"""Small direct output and symbolic family checks for RecalledPackets."""
from random import Random
from record_splits import conflicts, e, pairs, rank, safe, subsets


def build(v, g, d, h):
    fibres = {x: [(x, i) for i in range(int(x not in d)+h.get(x, 0))]
              for x in v}
    out = set().union(*map(set, fibres.values()))
    edges = {e(i, j) for x, y in g for i in fibres[x] for j in fibres[y]}
    return out, edges


def price(f, m, r, d, t):
    return min((max(d, f[l]+max(0, l-m+r))-t)//l for l in range(1, m+1))


def direct():
    rng = Random(151)
    total = recalls = marked = mixed = support = 0
    for _ in range(360):
        v = set(range(8))
        g = set()
        adj = {x: set() for x in v}
        for edge in pairs(sorted(v)):
            x, y = edge
            if rng.random() < .45 and safe(adj[x] & adj[y], g):
                g.add(edge)
                adj[x].add(y)
                adj[y].add(x)
        bad = conflicts(v, g)
        c = rank(v, bad)
        j = rng.choice([a for a in subsets(v) if a and safe(a, g)])
        m = len(j)
        d = {x for x in v if rng.random() < .57}
        r = len(j & d)
        original = [s for s in subsets(v) if safe(s, bad)]
        f = [0]+[c-max(len(s) for s in original if len(s & j) == l)
                 for l in range(1, m+1)]
        k = (v-d) | j
        bk = conflicts(k, g)
        depth = c-rank(v-d, bk)
        assert depth >= c-rank(v-d, bad)
        support += depth < c-rank(v-d, conflicts(v-d, g))
        for t in range(depth+1):
            h = price(f, m, r, depth, t)
            w, edges = build(v, g, d, {x: h for x in j})
            assert len(w) == len(v)-len(d)+m*h
            assert rank(w, conflicts(w, edges)) <= c-t
            total += 1
            recalls += bool(r and h)
            mixed += bool(t and h)
            marked += any(len(a) == 3 for a in bad)
        h = {x: rng.randrange(3) for x in j}
        w, edges = build(v, g, d, h)
        k = (v-d) | {x for x in j if h[x]}
        bk = conflicts(k, g)
        exact = max(len(s-d)+sum(h[x] for x in s & j)
                    for s in subsets(k) if safe(s, bk))
        assert rank(w, conflicts(w, edges)) == exact
    assert recalls and support and mixed
    print("prices, recalls, mixed, marked, changed support:", total, recalls,
          mixed, marked, support)


def intervals():
    rng = Random(4151)
    hits = repeated = adjacent = 0
    for _ in range(220):
        v = set(range(9))
        g = set()
        for edge in pairs(sorted(v)):
            x, y = edge
            if rng.random() < .4:
                common = {z for z in v-edge if e(x, z) in g and e(y, z) in g}
                if safe(common, g):
                    g.add(edge)
        c = rank(v, conflicts(v, g))
        d = {x for x in v if rng.random() < .8}
        a = {x for x in d if rng.random() < .85}
        depth = c-rank(v-d, conflicts(v-d, g))
        if depth < 2:
            continue
        initial = set(a)
        num = 0
        while a:
            k = (v-d) | a
            bad = conflicts(k, g)
            w, edges = build(v, g, d, dict.fromkeys(a, depth))
            lifted = conflicts(w, edges)
            projected = {frozenset(x for x, _ in f) for f in lifted}
            assert projected == bad
            out_rank = max(len(t-d)+depth*len(t & a) for t in subsets(k)
                           if safe(t, projected))
            if len(w) <= 13:
                assert rank(w, lifted) == out_rank
            s = max((s for s in subsets(k) if safe(s, bad)),
                    key=lambda s: len(s-d)+depth*len(s & a))
            assert out_rank == len(s-d)+depth*len(s & a)
            if out_rank <= c:
                break
            l = s & a
            assert len(l) >= 2 and c-len(s) < (depth-1)*len(l)
            assert s.isdisjoint(d-a) and safe(s, conflicts(v, g))
            hits += 1
            adjacent += any(edge <= a for edge in g)
            num += 1
            a -= l
        repeated += num >= 2
        if depth*len(a) <= len(d):
            assert len(initial-a) >= len(initial)-len(d)//depth
    assert hits and repeated and adjacent
    print("obstructions, repeated, adjacent tests:", hits, repeated, adjacent)


def fan():
    for s in range(3, 7):
        v = set(range(2*s+1))
        g = {e(2*i+1, 2*i+2) for i in range(s)} | {e(0, x) for x in v-{0}}
        assert rank(v, conflicts(v, g)) == 2*s
        assert rank(v-{0}, conflicts(v-{0}, g)) == s
        h = price([0, s-1], 1, 1, s, 1)
        w, edges = build(v, g, {0}, {0: h})
        assert h == s-1 and rank(w, conflicts(w, edges)) == 2*s


def packet(u, q, weights):
    # Condition on the labels, then solve the actual four-point paths.
    labels = set(range(u))
    path = set(range(4))
    g = {e(i, i+1) for i in range(3)}
    ans = {}
    for a in subsets(labels):
        size = sum(weights[x] for x in a)
        for i in labels:
            allowed = set(path)
            if i in a:
                allowed.remove(0)
            if a-{i}:
                allowed.remove(3)
            size += (q+1)*rank(allowed, g)
        ans[a] = size
    return ans


def family():
    for b in (2, 3, 5, 8):
        q, m = 2*b, 3
        sizes = [2*m]+[m]*(b-1)
        c = sum(2*u*(q+1)+1 for u in sizes)
        for u in set(sizes):
            full = packet(u, q, [1]*u)
            cap = max(full.values())
            assert all(cap-size == (1 if not a else 0 if len(a) == 1
                                    else q*len(a)+1)
                       for a, size in full.items())
        for j in range(1, b+1):
            k = sum(sizes[:j])
            output = max(packet(2*m, q, [j]*(2*m)).values())
            output += sum(2*u*(q+1)+int(i >= j)
                          for i, u in enumerate(sizes[1:], 1))
            assert output == c and 2*m*j-k == (j-1)*m
            for t in range(j+1):
                assert k-(j-t)*m == (t+1)*m
    print("fan and packet families passed")


if __name__ == "__main__":
    direct()
    intervals()
    fan()
    family()
