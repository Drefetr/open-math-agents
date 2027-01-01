"""TwinSplits. Exact small checks and a symbolic-family regression."""
from itertools import combinations
from random import Random

from deficit_routes import rank, subs
from split_completion import matching


def order_check(rng):
    n = rng.randrange(2, 7)
    points = set(range(n))
    arcs = {(a, a) for a in points}
    arcs.update((a, b) for a in points for b in points if rng.random() < .23)
    reach = set(arcs)
    for k in points:
        reach.update([(a, b) for a in points for b in points
                      if (a, k) in reach and (k, b) in reach])
    ideals = [s for s in subs(points)
              if all(i in s or j not in s for i, j in reach)]
    if len({len(s) for s in ideals}) < n+1:
        return
    if all(not (len(s) < len(t)) or s <= t for s in ideals for t in ideals):
        for i in points:
            assert all((i, j) not in reach or (j, i) not in reach for j in points-{i})
            assert sum((i, j) not in reach and (j, i) not in reach for j in points) <= 1
    left = {(i, j) for i, j in combinations(points, 2) if rng.randrange(2)}
    for s, t in combinations(ideals, 2):
        if len(s) == len(t):
            continue
        if len(s) > len(t):
            s, t = t, s
        # A deficient link matching gives a strict discount even allowing
        # a singleton on every common point and every applicable link edge.
        edges = frozenset((i, j+n) for i in s-t for j in t-s
                          if tuple(sorted((i, j))) in left)
        if matching(edges) >= len(s-t):
            continue
        blocks = [{i} for i in s & t]+[set(e) for e in left if set(e)&s and set(e)&t]
        assert any(len(z) < len(s) and all(z & e for e in blocks) for z in subs(points))


def move_check(rng):
    h = rng.randrange(3, 10)
    p = rng.randrange(1, h+4)
    seq = [min(h, (j//p+1)*p-1) for j in range(h+1)]
    for a in set(seq):
        for c in set(seq):
            if c >= a:
                count = sum(a <= j <= c for j in seq)
                assert count+a+h-c <= h+p and count+h-c <= h+1
    assert sum(i == j for i, j in combinations(seq, 2)) == (
        len(seq)//p*(p*(p-1)//2) + len(seq)%p*(len(seq)%p-1)//2)
    labels = set(range(h))
    rows = [set(rng.sample(sorted(labels), j)) for j in range(h+1)]
    # Abstract blockers include singleton and pair demands.
    left = [set(s) for s in subs(labels) if 1 <= len(s) <= 2 and rng.randrange(3) == 0]
    counts = [1]*(h+1)
    j = 1
    while j <= h:
        r = min(h, j+rng.randrange(3))
        alive = [s for s in left if all(s & rows[i] for i in range(j, r+1))]
        if any(len(z) < j and all(z & e for e in alive) for z in subs(labels)):
            counts[j-1] -= 1
            counts[j] += 1
        j = r+2
    assert sum(counts) == h+1
    types = {i for i in range(h+1) if counts[i]}
    for used in subs(types)[1:]:
        a, c = min(used), max(used)
        num = sum(counts[i] for i in used)
        assert num <= c-a+2
        assert num+h-c <= h+1  # left present
        if num+a > h+1:  # right present, need a discount on left
            alive = [s for s in left if all(s & rows[i] for i in used)]
            assert any(len(z)+num <= h+1 and all(z & e for e in alive)
                       for z in subs(labels))


def potential(adj, v):
    return sum(adj[i] & v == adj[j] & v for i, j in combinations(v, 2))


def example(h):
    # RowPacking family at t=h+1. Choose disjoint failing intervals.
    adj = {}
    def node():
        i = len(adj)
        adj[i] = set()
        return i
    def join(i, j):
        adj[i].add(j)
        adj[j].add(i)
    o, x = node(), node()
    for v in (o, x):
        join(v, node())
    drop, left, right = set(), [], []
    for i in range(2*h+1):
        a, b = node(), node()
        join(o, a)
        join(a, b)
        join(b, x)
        if i < h:
            left.append(a)
            right.append(b)
        else:
            c, d, e = node(), node(), node()
            for y, z in [(b, c), (c, d), (d, e), (e, a)]:
                join(y, z)
            drop.add(a)
    original = set(adj)
    old = original-drop
    cap = 2+h+2*(h+1)
    assert rank(adj, original) == cap
    assert rank(adj, old, [o, x]) == cap-h
    before = potential(adj, original)
    assert before == 0
    covers = [set(range(j)) for j in range(h+1)]
    counts = [1]*(h+1)
    moves = 0
    for j in range(1, h-1, 3):
        covers[j] = set(range(j-1)) | {j+1}
        assert len(covers[j] & covers[j+1]) == j-1
        counts[j-1] -= 1
        counts[j] += 1
        moves += 1
    base = (adj[o] | adj[x])-drop
    join(o, x)
    for j, c in enumerate(counts):
        omit = {left[i] if i in covers[j] else right[i] for i in range(h)}
        for _ in range(c):
            site = node()
            for y in base-omit:
                join(site, y)
    out = set(adj)-drop
    assert len(out) == len(original)
    assert all(not adj[i] & adj[j] & out for i in out for j in adj[i] & out)
    assert rank(adj, out) == cap
    assert potential(adj, out) >= before+moves > before


if __name__ == "__main__":
    rng = Random(151)
    for _ in range(160):
        order_check(rng)
        move_check(rng)
    for h in (3, 4, 6, 9):
        example(h)
    print("160 order inputs, 160 transfer inputs and four equal-order surgeries passed.")
