"""Exact controls for Contact.md. Standard library only, no certificates written."""
from functools import lru_cache
from itertools import combinations
from math import comb


def triangle_upper(k):
    # M3(k) <= R(3,k+1)-1 <= binom(k+2,2)-1.
    return comb(k + 2, 2) - 1


def host_upper(k):
    # Small caps from the proof in Contact.md, then independence only.
    return (0, 2, 5)[k] if k <= 2 else comb(k + 3, 3) - 1


@lru_cache(None)
def refund(t, cap, d, marked):
    limit = min(t, comb(cap - d + 3, 3) - 1)
    if not marked:
        return 2 * limit
    k = host_upper(cap - marked)
    return max(2 * z + min(limit - z, triangle_upper(k - z))
               for z in range(min(k, limit) + 1))


def support(t, a, q, cb, cm):
    # b bare and l marked contacts share t slots.
    return sum(sorted([max(cb, 0)] * a + [max(cm, 0)] * q, reverse=True)[:t])


def check_rows(cap):
    assert refund(20, cap, cap - 1, cap - 1) == 4
    assert refund(20, cap, cap - 2, cap - 2) == 11
    for a in range(cap + 1):
        for q in range(cap + 1 - a):
            for t in range(1, 21):
                for cb, cm in [(7, 2), (-1, 4), (2, 3), (3, -5), (-2, -3)]:
                    assert support(t, a, q, cb, cm) == max(
                        cb*b + cm*l
                        for b in range(min(a, t) + 1)
                        for l in range(min(q, t - b) + 1))
            # Set h = 0 and use the largest possible r to check the
            # special prices. Smaller D_I can only lower the bare coefficient.
            r = cap - a - q
            for live in (False, True):
                if live and q < 8:
                    continue
                pb = 2 * (cap - (9 if live else 1))
                for t in range(1, 21):
                    assert support(t, a, q, 2*r - pb, r) == r * min(t, q)
            assert r * min(20, q) == r * q

    # Balanced, abstract CutRows (q,r,a,h). No claim about graph realisation.
    active = [(10, 0, 0, h) for h in (1, 3) for _ in range(10)]
    count = 2 * cap
    low = 2 * ((cap + 3) // 4)
    idle = []
    for i in range(count):
        a = (40 + i) // count
        d = cap - 1 - int(i < low)
        idle.append((0, 0, a, d - a))
    assert all(min(x) >= 0 and sum(x) <= cap and sum(x[:2]) != 1
               for x in active + idle)
    for ix in (0, 2):
        assert sum(x[ix+1] for x in active) == sum(x[ix] for x in idle)
        assert sum(x[ix] for x in active) % 2 == sum(x[ix+1] for x in idle) % 2 == 0
    links = sorted(2*(cap*h + (cap - 9)*a + r) for q, r, a, h in active)
    slack = {}
    for t in range(1, 21):
        flow = sum(r * min(t, q) for q, r, _, _ in active + idle)
        holes = sum(2 * min(t, comb(cap - sum(x) + 3, 3) - 1) for x in idle)
        slack[t] = flow + holes + sum(links[:t]) - 2*t*count
    assert [t for t, v in slack.items() if v < 0] == [10]
    print(f"C={cap}  refunds=(4,11)  only failure t=10  "
          f"slack t=9,10,11,20: {tuple(slack[t] for t in (9,10,11,20))}")


def subsets(mask):
    while mask:
        yield mask
        mask = (mask - 1) & mask
    yield 0


def check_graphs(n):
    vertices = range(n)
    sets = range(1 << n)
    members = [[x for x in vertices if mask >> x & 1] for mask in sets]
    pairs = list(combinations(vertices, 2))
    graphs = anchors = 0
    for graph in range(1 << len(pairs)):
        adj = [0] * n
        marked = [0] * n
        edges = [edge for i, edge in enumerate(pairs) if graph >> i & 1]
        for x, y in edges:
            adj[x] |= 1 << y
            adj[y] |= 1 << x
        if any(adj[x] & adj[y] & adj[z] for x, y in edges
               for z in members[adj[x] & adj[y]]):
            continue
        graphs += 1
        forbidden = []
        for x, y in edges:
            common = adj[x] & adj[y]
            xy = (1 << x) | (1 << y)
            if not common:
                forbidden.append(xy)
                continue
            marked[x] |= 1 << y
            marked[y] |= 1 << x
            forbidden.extend(xy | (1 << z) for z in members[common] if z > y)
        safe = [all(s & f != f for f in forbidden) for s in sets]
        cap = max(len(members[s]) for s in sets if safe[s])

        for d in sets:
            if not safe[d]:
                continue
            anchors += 1
            p = sum(1 << x for x in vertices
                    if not (d >> x & 1) and safe[d | (1 << x)])
            bad = [(1 << x) | (1 << y) for x, y in edges if adj[x] & adj[y] & d]
            for r in subsets(p):
                if any(r & f == f for f in bad):
                    continue
                assert len(members[r]) <= host_upper(cap - len(members[d]))
                # Stronger version, even ambient-safe subsets lift.
                if safe[r]:
                    assert safe[d | r]

        for y in vertices:
            costs = []
            for x in vertices:
                if x == y:
                    continue
                direct = (adj[x] >> y) & 1
                bare = ((adj[x] ^ marked[x]) & adj[y]).bit_count()
                both = (marked[x] & marked[y]).bit_count()
                costs.append(min(2, 2*direct + 2*bare + both))
            # Cheapest t costs realise the largest possible shortfall.
            costs.sort()
            for t in range(1, n):
                bound = refund(t, cap, adj[y].bit_count(), marked[y].bit_count())
                assert 2*t - sum(costs[:t]) <= bound
    print(f"n={n}  labelled K4-free graphs={graphs}  safe anchors={anchors}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to execute the assertions")
    for c in (19, 20, 21):
        check_rows(c)
    for n in range(1, 7):
        check_graphs(n)
