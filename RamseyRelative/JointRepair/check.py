"""Local graph controls. Python 3.10+, no external dependencies."""
from collections import Counter
from itertools import combinations, product
from functools import cache

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def subsets(mask):
    x = mask
    while x:
        yield x
        x = (x-1) & mask
    yield 0


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask -= bit


def independent(adj, mask):
    return all(not adj[i] & mask for i in members(mask))


def edge(adj, x, y):
    adj[x] |= 1 << y
    adj[y] |= 1 << x


def profile():
    rows = ((1, 6, 26, 42), (6, 17, 37, 40), (21, 25, 26, 36))
    g = [0]*18
    for i in (0, 2, 4):
        edge(g, i, i+1)
    for i, row in enumerate(rows):
        for a, m in enumerate(row):
            x = 6 + 4*i + a
            for y in members(m):
                edge(g, x, y)
            for j in range(i):
                for b, n in enumerate(rows[j]):
                    if not m & n:
                        edge(g, x, 6 + 4*j + b)
    assert sum(x.bit_count() for x in g) == 94
    assert all(independent(g, x) for x in g)
    groups = [15 << (6+4*i) for i in range(3)]
    assert all(independent(g, mask) for mask in groups)

    @cache
    def alpha(m):
        if not m:
            return 0
        x = next(members(m))
        rest = m ^ (1 << x)
        return max(alpha(rest), 1+alpha(rest & ~g[x]))

    bounds = [alpha(63 + sum(groups[i] for i in members(k))) for k in range(8)]
    assert bounds == [3, 4, 4, 5, 4, 5, 5, 6]
    print("18-site profile", bounds)


def shapes():
    # Choose any submatching between each two original edges.
    choices = []
    for i, j in combinations(range(3), 2):
        pairs = [(2*i+x, 2*j+y) for x, y in product(range(2), repeat=2)]
        choices.append([[(a,b) for k,(a,b) in enumerate(pairs) if m >> k & 1]
                        for m in (0, 1, 2, 4, 8, 6, 9)])
    found = Counter()
    for lists in product(*choices):
        edges = sum(lists, [])
        j = [0]*6
        for a,b in edges:
            edge(j,a,b)
        if not all(independent(j, m) for m in j):
            continue
        tau = 6-max(m.bit_count() for m in subsets(63) if independent(j,m))
        if tau != 3 or len(edges) > 4:
            continue
        # Every tip can use at most one endpoint of each original pair.
        tips = [s for s in subsets(63) if all((s >> i & 3) != 3 for i in (0,2,4))]
        req = [[(1 << a) | (1 << b) for a,b in edges
                if (s >> a & 1) and (s >> b & 1)] for s in tips]
        assert any(all(not r or any(all(e >> u & 1 for e in r)
                                       for u in members(B)) for r in req)
                   for B in subsets(63) if B.bit_count() == 3)
        found[len(edges)] += 1
        if len(edges) == 3:
            assert all(len(lst) == 1 for lst in lists)
            assert all(m.bit_count() == 1 for m in j)
        else:
            assert sorted(m.bit_count() for m in j) == [1,1,1,1,2,2]
            assert any(j[a].bit_count() == j[b].bit_count() == 2 for a,b in edges)
    assert found == {3: 8, 4: 24}, found
    print("Crossing shapes by edge count", dict(found))


def safe(g, domain, mask):
    if mask & ~domain:
        return False
    for x in members(mask):
        for y in members(g[x] & mask):
            tips = g[x] & g[y]
            if tips & mask or not tips & domain:
                return False
    return True


def reopen():
    # x,u,y,v = 0..3, hub 4, private cover label p=5, old R=6..8.
    # Every contact with a root or the hub, and every edge off them,
    # is allowed subject to the two local row hypotheses. Fix tip 6 of uy.
    # A retained label misses the two original matched edges as a tip.
    allv = (1 << 9)-1
    r = 0b111 << 6
    rp = r | 32
    counts = Counter()
    selections = 0
    for chord in range(2):
        base = [0]*9
        for i in range(4):
            edge(base,4,i)
            if i < 3:
                edge(base,i,i+1)
        if chord:
            edge(base,0,3)
        allowed = [m for m in range(32) if m & 3 != 3 and m & 12 != 12
                   and not (chord and m & 9 == 9)]
        priv = [m for m in allowed if m & 3 == 2]
        for attach in product(priv, [6], allowed, allowed):
            g0 = base[:]
            for i,m in enumerate(attach,5):
                for a in members(m):
                    edge(g0,i,a)
            # 6 cannot see 4 by clique freedom.
            for bits in range(64):
                g = g0[:]
                for i,(a,b) in enumerate(combinations(range(5,9),2)):
                    if bits >> i & 1:
                        edge(g,a,b)
                if any(not independent(g, g[a] & g[b]) for a in range(9)
                       for b in members(g[a])):
                    continue
                if not all(independent(g, g[i] & d) and
                           all(g[i] & g[q] for q in members(g[i] & d))
                           for i,d in ((0,r|8),(1,r|8),(2,rp|1),(3,rp|1))):
                    continue
                z = r & g[1] & g[2]
                assert z and not (chord and g[0] & g[3] & r)
                reason = ("bare" if not g[1] & g[5] else
                          "tip" if g[5] & 4 else "link")
                row = (g[1] & r) if reason == "link" else z | 32
                assert independent(g,row)
                # Site 9 sees exactly the chosen row on the enlarged exterior.
                out = g[:] + [0]
                for x in members(row):
                    edge(out,9,x)
                counts[reason] += 1
                for a in subsets(rp | 512):
                    if safe(out,rp | 512,a):
                        back = (a & rp) | (15 if a & 512 else 13)
                        assert safe(g,allv,back)
                        assert back.bit_count() == a.bit_count()+3
                        selections += 1
    assert len(counts) == 3
    print("Reopening hosts by case", dict(counts), "safe selections", selections)


def square():
    # Original pairs 01 and 23. Attach tips on 12 and 30.
    for m in range(1,8):
        n = 5 + 2*m
        allv = (1 << n)-1
        g = [0]*n
        for i in range(4):
            edge(g,i,(i+1) % 4)
            edge(g,i,4)
        z = ((1 << m)-1) << 5
        w = z << m
        for group, ends in ((z,(1,2)), (w,(3,0))):
            for x in members(group):
                for y in ends:
                    edge(g,x,y)
        joined = g[:]
        for x,y in product(members(z),members(w)):
            edge(joined,x,y)
        triples = [15 ^ (1 << i) for i in range(4)]
        for t in triples:
            assert sum(not safe(g,allv,t | (1 << i)) for i in members(z | w)) == m
        for a in subsets(z | w):
            assert safe(g,allv,a | 3) and safe(g,allv,a | 12)
            can = any(safe(g,allv,a | t) for t in triples)
            assert can == safe(joined,z | w,a)
            assert can == (not (a & z and a & w))
    print("Two-class adaptive return checked for m=1 to 7")


def traces():
    def extend(g):
        if len(g) == 7:
            yield g
            return
        for row in subsets((1 << len(g))-1):
            if independent(g,row):
                h = g+[0]
                for x in members(row):
                    edge(h,len(g),x)
                yield from extend(h)

    full = Counter()
    total = 0
    for g in extend([]):
        total += 1
        for c in (3,4):
            row = next((r for r in subsets(127) if r.bit_count() == c and
                        independent(g,r)), None)
            if row is None:
                full[c] += 1
            for a in subsets(127):
                if a.bit_count() == 8-c:
                    assert (not independent(g,a)) if row is None else (a & row)
    assert total == 133501 and full == {4:13842}
    count = 0
    for d in range(1,10):
        for k in range(d//2+1,d+1):
            f = (1 << d)-1
            p = (1 << k)-1
            for a in subsets(f):
                for b in subsets(f if not a else 0 if a & p else f ^ p):
                    for j in subsets(p >> 1):
                        left = a | j
                        right = b | (j & a)
                        assert left.bit_count() + right.bit_count() == (
                            a.bit_count() + b.bit_count() + j.bit_count())
                        assert min(left.bit_count(),right.bit_count()) < k
                        count += 1
    assert count == 677717
    print("Trace graphs", total, "full-row cases", dict(full), "replacements", count)


if __name__ == "__main__":
    profile()
    shapes()
    reopen()
    square()
    traces()
