"""Exact local checks for SharedBills. No Ramsey endpoint computation."""
from fractions import Fraction as F
from math import ceil

from shared_diamond_payments import forbidden, safe, sets


def peel(users, w, adj, cutoff):
    rem = set(users)
    groups = []
    while rem:
        best = max((sum(w[y] for y in adj[v] & rem), v) for v in rem)
        if best[0] <= cutoff:
            break
        selected = adj[best[1]] & rem
        groups.append(selected)
        rem -= selected
    return groups, rem


def step(w, users, adj, p, a, limit, stats):
    z = sum(w[x] for x in users)
    h = max(1, ceil(limit / a))
    g = 2*h*h
    if z > limit:
        stats.add("forced")
        return [(F(1), w, True)]
    groups, rem = peel(users, w, adj, a)
    assert len(groups) <= h
    # Combine padded empty outcomes into one event.
    out = [(1-p, set(), False), (p/2, rem, True)]
    for c in groups:
        inner, rest = peel(c, w, adj, a/(2*h))
        assert len(inner) <= g
        out.append((p/(4*h), rest, True))
        if inner:
            stats.add("inner")
        for sub in inner:
            assert all(not (adj[x] & sub) for x in sub)
            out.append((p/(4*h*g), sub, True))
    padding = 1-sum(prob for prob, _, _ in out)
    assert padding >= 0
    if padding:
        out.append((padding, set(), True))
    branches = []
    for prob, kept, paid in out:
        new = {x: (v if x not in users else v/prob if x in kept else F(0))
               for x, v in w.items()}
        branches.append((prob, new, paid))
    for x in w:
        assert sum(prob*b[x] for prob, b, _ in branches) == w[x]
        if x in users:
            val = sum(prob*b[x]*sum(b[y] for y in adj[x] & users)
                      for prob, b, _ in branches)
            assert val <= 2*a*w[x]/p
    return branches


def sample_checks():
    # A triangle of users requires the second round.
    adj = {0: {1, 2}, 1: {0, 2}, 2: {0, 1, 3}, 3: {2, 4}, 4: {3}}
    pool = set(adj)
    requests = [({0, 1, 2, 3}, 5, 3), ({0, 1, 4}, 4, 2),
                ({1, 2, 4}, 6, 1)]
    k, c, p = 3, 18, F(1, 2)
    a = p*c/(4*k)
    stats = set()
    law = [(F(1), dict.fromkeys(pool, F(1)), set(), F(0))]
    var_bound = price_bound = F(0)
    for j, (users, limit, cost) in enumerate(requests):
        h = ceil(limit/a)
        var_bound += (8*h**3/p)*limit*len(users)
        price_bound += cost*(p+F(len(users), limit))
        future = {x: sum(x in s for s, _, _ in requests[j+1:]) for x in pool}
        new_law = []
        for prob, w, paid, total in law:
            z = sum(w[x] for x in users)
            before = total+z+sum(w[x]*future[x] for x in pool)
            after = F(0)
            for q, b, yes in step(w, users, adj, p, a, limit, stats):
                after += q*(total+z+sum(b[x]*future[x] for x in pool))
                new_law.append((prob*q, b, paid | ({j} if yes else set()), total+z))
            assert before == after
        law = new_law
    assert stats == {"forced", "inner"}
    assert sum(t[0] for t in law) == 1
    mean = sum(len(s) for s, _, _ in requests)
    assert sum(q*z for q, _, _, z in law) == mean
    assert sum(q*(z-mean)**2 for q, _, _, z in law) <= k*k*var_bound
    assert sum(q*sum(requests[j][2] for j in paid)
               for q, _, paid, _ in law) <= price_bound
    for x in pool:
        assert sum(q*w[x] for q, w, _, _ in law) == 1
        assert sum(q*w[x]*sum(w[y] for y in adj[x]) for q, w, _, _ in law) <= 2*c
        assert all(not w[x] or all(j in paid for j, (s, _, _) in enumerate(requests)
                                   if x in s) for _, w, paid, _ in law)
    return len(law)


def assignment():
    # Synthetic resource families exercise the final-veto argument only.
    cells = {i: i//2 for i in range(30)}
    bare = [{i} for i in range(8)]
    diamonds = [{12, 14, 16}, {13, 15, 17}, {20, 22, 24}, {21, 23, 25}]
    rows = [bare, [{0}, {1}], diamonds, bare, diamonds, bare, diamonds]
    m, t, limit = 4, 2, 2
    loads = dict.fromkeys(cells, 0)
    failures, completed = [], []
    for row in rows:
        used, chosen = set(), []
        for i in range(m):
            if i % t == 0:
                banned = set()
            saturated = {v for v in cells if loads[v] == limit}
            viable = [r for r in row if not r & (used | saturated)
                      and not banned.intersection(cells[v] for v in r)]
            if not viable:
                failures.append((row, used, banned, saturated))
                break
            rec = viable[0]
            chosen.append(rec)
            used.update(rec)
            banned.update(cells[v] for v in rec)
            for v in rec:
                loads[v] += 1
        else:
            completed.append(chosen)
    final = {v for v in cells if loads[v] == limit}
    assert completed and failures and max(loads.values()) <= limit
    assert any(sat < final for _, _, _, sat in failures)
    assert len(final)*limit <= 3*len(rows)*m
    for row, used, banned, sat in failures:
        assert sat <= final and len(used) < 3*m and len(banned) < 3*t
        assert all(rec & (final | used) or banned.intersection(cells[v] for v in rec)
                   for rec in row)
    for chosen in completed:
        assert sum(map(len, chosen)) == len(set().union(*chosen))
        for c in set(cells.values()):
            assert sum(any(cells[v] == c for v in r) for r in chosen) <= ceil(m/t)


def returns():
    # One common spare tip pays two spokes. The same omitted position
    # buys both bare contacts. Another position depends on the selection.
    v = set(range(12))
    e = {frozenset(p) for p in [(0, 2), (0, 3), (2, 3), (4, 2), (4, 3),
                                (1, 5), (1, 6), (5, 6), (4, 5), (4, 6),
                                (0, 7), (1, 7), (8, 10), (9, 11), (10, 11)]}
    fs = forbidden(v, e)
    y = {7, 8, 9}
    pool = {0, 1}
    local = {x: forbidden(v-y-{x, 4}, e) for x in pool}
    common = forbidden(v-y-pool-{4}, e)
    seen = set()
    for t in sets(v-y-pool-{4}):
        if not safe(t, common):
            continue
        choice = 9 if 10 in t else 8
        seen.add(choice)
        assert safe(t | {7, choice}, fs)
        for x in pool:
            assert safe(t, local[x]) and safe(t | {choice, x}, fs)
            assert not safe(t | {7, choice, x}, fs)
        assert safe(t | {choice} | pool, fs)
    assert seen == {8, 9}
    # Keeping the spare tip instead makes an actual blocking pair usable.
    assert safe({2, 3}, forbidden(v-y-pool, e))
    assert not safe({2, 3}, common)
    assert not safe({0, 2, 3}, fs)


if __name__ == "__main__":
    paths = sample_checks()
    returns()
    assignment()
    print("SharedBills passed:", paths, "weighted paths, forced payments, final veto and mixed returns")
