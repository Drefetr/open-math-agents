"""Small controls for ReservedTips. No Ramsey numbers or asymptotic constants."""
from itertools import combinations, product
from random import Random

from repeated_opening import links, safe


def control(b, r):
    z = -1
    W = set(range(b))
    Z = {x: set(range(b+x*r, b+(x+1)*r)) for x in W}
    reserve = set.union(*Z.values())
    edges, rows = [], []
    k = b+b*r
    for _ in range(r):
        row = {}
        for x in W:
            u, v = k, k+1
            k += 2
            row[x] = frozenset((u, v))
            edges.append((u, v))
            edges.extend(product((u, v), {x, z} | Z[x]))
        rows.append(row)
    vertices = set(range(k)) | {z}
    G = links(edges, vertices)
    H = vertices - W - reserve
    used = set()
    for row in rows:
        T = set.union(set(), *row.values())
        live = links(edges, H)
        larger = links(edges, H | reserve)
        assert safe(T, live) and safe(T, larger)
        assert not safe(T, links(edges, H-{z}))
        assert safe(T, links(edges, (H | reserve)-{z}))
        # Tentative assignments at a failed attempt must leave stock unchanged.
        tentative = {x: min(Z[x] & reserve) for x in W}
        assert len(set(tentative.values())) == b
        retired = set()
        for x, e in row.items():
            assert live[e] == {z}
            assert not safe(T | {x}, G)
            tip = max(larger[e] & Z[x])
            support = e | {tip}
            assert safe(e, links(edges, support))
            assert not used & support
            used.update(support)
            retired.add(tip)
        H -= T
        reserve -= retired
    assert len(used) == 3*b*r and not reserve


def adaptive():
    # Overlapping tip lists vary at successive uses of one owner. Check every
    # ordered list sequence and every possible greedy consumption history.
    total = 0
    for m in range(1, 5):
        menus = list(map(set, combinations(range(m+1), m)))
        for seq in product(menus, repeat=m):
            states = {frozenset()}
            for tips in seq:
                after = set()
                for used in states:
                    choices = tips-used
                    assert choices
                    for y in choices:
                        after.add(used | {y})
                states = after
            total += 1
    print("Changing tip-list sequences passed:", total)


def quotas():
    rng = Random(151)
    for _ in range(300):
        a = rng.randint(1, 3)
        q = rng.randint(1, 5)
        b = 64*a*q + 16*rng.randint(0, 6)
        R = rng.randint(1, 3*b//q)
        r = R*q//b
        m = (2*R*q+b-1)//b
        assigned = [0]*b
        for step in range(R):
            limit = r if sum(v >= r for v in assigned) < b//2 else m
            request = [i for i, v in enumerate(assigned) if v < limit]
            assert len(request) >= b//2
            for i in rng.sample(request, q):
                assigned[i] += 1
        assert max(assigned) <= m
        assert sum(v >= r for v in assigned) >= b//2
    print("300 balanced quota runs passed.")


def mixed_stall():
    # Three direct blockers. Only pivot 7 owns a reserve. The reserve
    # vertices 11,12 are also tips of the other blockers, but owned by 7.
    T = set(range(6))
    D, Z = {6}, {10, 11, 12}
    owners = {7: Z, 8: set(), 9: set()}
    E = [(0, 1), (2, 3), (4, 5)]
    for i, e in enumerate(E.copy()):
        E += list(product(e, (6, 7+i, 10+i)))
    H, K = T | D, T | D | Z
    G = links(E, K | {7, 8, 9})
    live, larger = links(E, H), links(E, K)
    assert safe(T, live)
    tentative = set()
    for i, e in enumerate(E[:3]):
        x = 7+i
        pair = frozenset(e)
        assert G[pair] == {x, 6, 10+i}
        choices = larger[pair] & owners[x] or live[pair]
        if x == 9:
            assert choices <= tentative
        else:
            tentative.add(min(choices-tentative))
    assert tentative == {6, 10}
    # Cancel the attempt. Remove only 6. The tentative private tip 10
    # remains in the larger graph. Every lost edge is bare in search.
    assert safe(T, links(E, K-D))
    assert 10 in links(E, K-D)[frozenset((0, 1))]
    assert all(not safe(set(e), links(E, H-D)) for e in E[:3])


if __name__ == "__main__":
    for b, r in ((2, 2), (7, 4), (32, 9)):
        control(b, r)
    mixed_stall()
    adaptive()
    quotas()
    print("Live and reserved support controls passed.")
