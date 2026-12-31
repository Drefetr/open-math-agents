"""Regression controls for BalancedRequests.md."""
from collections import Counter
from itertools import combinations
from cut_rewiring import conflicts, edge, powers


def check(s=4, a=2):
    idx = set(range(s))
    old = set(range(2*s))
    sites = set(range(2*s, 4*s))
    v = old | sites
    base = {edge(i, i+s) for i in idx | set(range(2*s, 3*s))}
    h, q = a+1, s-a
    assert q+h-1 == s
    counts = Counter()
    owners = {i: 2*s+i for i in idx}
    for step in range(2):
        loser = {i: 5*s+2*i-owners[i] for i in idx}
        g = base | {edge(i, owners[i]) for i in idx}
        bad = conflicts(v, g)
        events = []
        for t in combinations(v, s+a+1):
            t = frozenset(t)
            if any(b <= t for b in bad):
                continue
            request = {(i, loser[i]) for i in idx if {i, loser[i]} <= t}
            if len(request) == len(t & sites):
                assert len(request) >= h
                events.append(t)
        assert all(any(not e.intersection(y) for e in events)
                   for y in combinations(v, q-1))
        assert all(e.intersection(list(loser.values())[:q]) for e in events)
        assert all(any({i, loser[i]} <= e for e in events) for i in idx)
        counts.update(loser.items())
        for w in (idx, set(loser.values()), set(loser.values()) | {owners[0]}):
            for t in combinations(w, len(w)-q+1):
                assert max(len(e.intersection(t)) for e in events) >= h
        owners = loser
    assert len(counts) == 2*s and set(counts.values()) == {1}
    print("Sharp matching size, cycle length:", s, 2)


def slack():
    # A four-point remainder with two frozen conflicts cannot return three.
    w = set(range(5))
    bad = conflicts(w, {edge(0, 1), edge(2, 3)})
    q, h = 2, 3
    assert len(w)-(q+h-1) == 1
    ranks = [max(len(t) for t in powers(a) if not any(b <= t for b in bad))
             for a in combinations(w, len(w)-q+1)]
    assert min(ranks) == 2 and max(ranks) == h
    print("Residual ranks:", ranks)


if __name__ == "__main__":
    check()
    slack()
