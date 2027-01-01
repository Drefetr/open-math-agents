"""Finite regressions for RowPacking. Standard library only."""
from itertools import combinations, combinations_with_replacement
from random import Random

from deficit_routes import partitions, rank, subs
from prescribed_completion import edge, ok
from seed_payment import conflicts


def price(menu, part):
    z = [menu[i] for i in part]
    return max(x[0] for x in z)-sum(min(a) for a in zip(*(x[1:] for x in z)))


def greedy(menu, rng):
    ids = frozenset(range(len(menu)))
    opt = min(sum(max(0, price(menu, part)) for part in p) for p in partitions(ids))
    seq = []
    while True:
        candidates = list(ids)
        rng.shuffle(candidates)
        for i in candidates:
            if all(len(s)+1 <= price(menu, [seq[j] for j in s]+[i])
                   for s in subs(range(len(seq)))):
                seq.append(i)
                break
        else:
            assert len(seq) == opt
            return seq


def costs(rng):
    width = rng.randrange(1, 5)
    menu = [(rng.randrange(6),)+tuple(rng.randrange(3) for _ in range(width))
            for _ in range(rng.randrange(1, 6))]
    ans = greedy(menu, rng)
    # Direct feasibility at the first forbidden cardinality.
    for test in combinations_with_replacement(range(len(menu)), len(ans)+1):
        assert any(len(s) > price(menu, [test[i] for i in s])
                   for s in subs(range(len(test))) if s)
    h = rng.randrange(5)
    rows = [(h+1, rng.randrange(5), rng.randrange(5)) for _ in range(5)]
    assert len(greedy(rows, rng)) == len(set().union(
        *(set(range(a, h-b+1)) for _, a, b in rows)))


def marked(rng):
    v = frozenset(range(7))
    es = {edge(0, 1), edge(1, 2), edge(2, 0)}
    for i, j in combinations(v, 2):
        if rng.random() < .4:
            e = es | {edge(i, j)}
            if not any(all(edge(u, w) in e for u, w in combinations(q, 2))
                       for q in combinations(v, 4)):
                es = e
    f = conflicts(v, es)
    safe = [s for s in subs(v) if ok(s, f)]
    c = max(map(len, safe))
    a = frozenset([0, 1])  # actual marked pair, with a singleton projection
    k = frozenset([rng.randrange(3, 7)])
    ext = v-a-k
    proj = [w-a for w in f if w & a and not w & k]
    rows = rng.sample([s for s in safe if s <= ext], 5)
    menu = []
    for row in rows:
        inside = {e for e in es if e <= row}
        isolated = row-set().union(*inside)
        def compatible(s):
            return not s & isolated and ok(s, inside)
        h = c-max(len(s) for s in safe if a <= s and not k & s and compatible(s-a))
        # Two families based on the support size. Price each using actual traces.
        ds = []
        for j in (1, 2):
            family = [w for w in proj if len(w) == j]
            ds.append(max(min(len(d) for d in subs(s) if ok(s-d, family))
                          for s in safe if s <= ext and compatible(s)))
        menu.append((h, *ds))
    seq = greedy(menu, rng)
    out = set(v-k)
    new = {e for e in es if e <= out}
    for j, i in enumerate(seq, 7):
        out.add(j)
        new.update(edge(j, x) for x in rows[i])
    ff = conflicts(out, new)
    assert not any(ok(s, ff) for s in subs(out) if len(s) > c)
    return len(seq)


def control(h, t):
    adj = {}
    def node():
        i = len(adj)
        adj[i] = set()
        return i
    def join(i, j):
        adj[i].add(j)
        adj[j].add(i)
    o, x = node(), node()
    r, top, drop = set(), {x}, set()
    for z in (o, x):
        leaf = node()
        r.add(leaf)
        join(z, leaf)
    left, right = [], []
    for i in range(h+t):
        a, b = node(), node()
        join(o, a)
        join(a, b)
        join(b, x)
        top.add(a)
        if i < h:
            r.add(b)
            left.append(a)
            right.append(b)
        else:
            c, d, e = node(), node(), node()
            for u, w in [(b, c), (c, d), (d, e), (e, a)]:
                join(u, w)
            r.update([c, e])
            top.add(d)
            drop.add(a)
    v = set(adj)
    cap = 2+h+2*t
    assert len(r) == cap == len(top)+1 and not r & top
    assert rank(adj, v, r) == rank(adj, v) == cap
    assert rank(adj, v, top) >= len(top)
    assert rank(adj, v, [o, x]) == cap-h
    assert [len(s & r) for s in (adj[o], adj[x], adj[o] | adj[x])] == [1, h+1, h+2]
    old = v-drop
    assert all(rank(adj, old, [u]) == cap for u in old)
    base = (adj[o] | adj[x])-drop
    join(o, x)
    out = old.copy()
    for i in range(h+1):
        z = node()
        out.add(z)
        for w in base-set(left[:i]+right[i:]):
            join(z, w)
    assert len(out) == len(v)+h+1-t
    assert all(not adj[i] & adj[j] & out for i in out for j in adj[i] & out)
    assert rank(adj, out) == cap


if __name__ == "__main__":
    for size in (2, 5):
        v = set(range(size))
        es = {edge(i, (i+1) % size) for i in v}
        for deleted in subs(v):
            for row in subs(v-deleted):
                if ok(row, es):
                    assert max(len(s) for s in subs(v-row-deleted)
                               if ok(s, es)) >= size//2-len(deleted)
    rng = Random(151)
    for _ in range(120):
        costs(rng)
    installed = sum(marked(rng) for _ in range(160))
    assert installed
    for h, t in [(4, 2), (5, 4), (8, 4), (10, 6)]:
        control(h, t)
    print("120 partition and split checks, 160 marked cases with",
          installed, "sites, and four order gains passed.")
