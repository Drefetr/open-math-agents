"""Direct controls for Pairs.md §5. Standard library only."""
from itertools import combinations, product


def gadget():
    # Two pentagons, a belt, two poles, then duplicate every vertex.
    edges = set()
    for i in range(5):
        j = (i + 1) % 5
        edges.update([(10, i), (11, 5+i), (i, j), (5+i, 5+j),
                      (i, 5+i), (j, 5+i)])
    return [(2*u+i, 2*v+j) for u, v in edges for i, j in product(range(2), repeat=2)]


def build(width):
    adj = []

    def new(count):
        start = len(adj)
        adj.extend(set() for _ in range(count))
        return set(range(start, start+count))

    def join(left, right):
        for a, b in product(left, right):
            assert a != b
            adj[a].add(b)
            adj[b].add(a)

    roots = new(4)
    hub, = new(1)
    sides = [new(2), new(2)]
    cross = new(width)
    join({1, 2}, cross)
    join(sides[0] | sides[1], cross)
    join({1}, {2})
    for r in sorted(roots):
        side = sides[r//2]
        join({r}, {r ^ 1})
        join({r}, side | {hub})
        join(new(2), side | {hub, r})
        for _ in range(1 if r in (1, 2) else 2):
            y = new(1)
            z = new(2)
            join(y, {hub, r} | z)
            join(z, side | {r})
    glue = [(u, v) for u in range(len(adj)) if u not in roots
            for v in sorted(adj[u]) if u < v]
    patch = gadget()
    for u, v in glue:
        copy = [u, v] + sorted(new(22))
        copy[1], copy[2] = copy[2], copy[1]  # Identify an edge, 0--2.
        for i, j in patch:
            join({copy[i]}, {copy[j]})
    return adj


def verify_host(adj):
    """All links are connected, triangle-free, nonbipartite and thick."""
    def color(domain):
        parity = {min(domain): 0}
        queue = list(parity)
        odd = False
        for v in queue:
            for w in adj[v] & domain:
                if w not in parity:
                    parity[w] = 1 - parity[v]
                    queue.append(w)
                odd |= parity[w] == parity[v]
        assert set(queue) == domain
        return odd

    assert color(set(range(len(adj))))
    for link in adj:
        assert color(link)
        for v in link:
            tips = link & adj[v]
            assert len(tips) >= 3
            assert all(not (tips & adj[t]) for t in tips)


def maximum_independent(adj, domain):
    ordered = sorted(domain)
    for size in range(len(ordered), -1, -1):
        for subset in combinations(ordered, size):
            if all(a not in adj[b] for a, b in combinations(subset, 2)):
                return set(subset)
    raise AssertionError


def price(adj, pair):
    deletion = set(pair)
    for a, b in (pair, pair[::-1]):
        keep = maximum_independent(adj, adj[a] - adj[b] - {b})
        deletion.update(adj[a] - keep)
    return deletion


def verify_loss(adj, roots, deletion):
    """Prove upper and lower bounds independently on the given deletion."""
    forced = set(roots)
    for a, b in combinations(roots, 2):
        if b in adj[a]:
            tips = adj[a] & adj[b]
            assert tips and not tips & roots
            forced.update(tips)
    assert forced <= deletion
    # Every retained contact set is independent, so all ambient-safe sets lift.
    for r in roots:
        left = adj[r] - deletion
        assert all(not adj[z] & left for z in left)
    # Greedily pack disjoint intact triangles on exterior link edges.
    # Each one separately forces a deletion even for intrinsic safety.
    blocked = set(forced)
    packed = 0
    for r in sorted(roots):
        for a, b in combinations(sorted(adj[r] - forced), 2):
            if a in blocked or b in blocked or a not in adj[b]:
                continue
            support = (adj[a] & adj[b]) - blocked
            if support:
                blocked.update([a, b, max(support)])
                packed += 1
    assert len(forced) + packed == len(deletion)
    return len(forced), packed


def control(width):
    adj = build(width)
    verify_host(adj)
    roots = set(range(4))
    assert all(len(adj[r]) - len(maximum_independent(adj, adj[r])) == 5 for r in roots)
    rows = []
    for pair in [(0, 1), (2, 3)]:
        row = price(adj, pair)
        assert verify_loss(adj, set(pair), row) == (5, 4)
        rows.append(row)
    common = set.intersection(*(adj[i] for i in roots))
    assert len(common) == 1
    assert rows[0] & rows[1] == common | {1, 2}
    tips = adj[1] & adj[2]
    union = rows[0] | rows[1]
    assert len(tips - union) == width
    joint = union | tips
    forced, packed = verify_loss(adj, roots, joint)
    assert (forced, packed) == (9 + width, 6)
    assert len(joint) == sum(map(len, rows)) - 1 + len(tips) - 3
    print(len(adj), "vertices,", len(tips), "cross tips, pair losses",
          list(map(len, rows)), "joint", len(joint), "=", forced, "+", packed)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for w in (2, 3, 4):
        control(w)
