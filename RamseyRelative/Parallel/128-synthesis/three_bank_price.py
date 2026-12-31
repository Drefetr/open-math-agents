"""Exact small controls for ThreeBankPrice.md. No graph search."""
from fractions import Fraction

from exchange_prices import triangles
from protected_payment import edge, host, price, safe, subsets


def split():
    # The same x occurs in both conflicts, but their W-parts are disjoint.
    Q, W, R = set("abcdefg"), set("wuv"), set("xy")
    bad = host(triangles("xab", "ycd", "wxy", "xuv")
               | {edge("w", "e"), edge("u", "f"), edge("v", "g")})
    assert all(safe(bad, bank) for bank in (Q, W, R))
    assert all(len(f & Q) != 1 for f in bad if len(f) == 3)
    cap = max(len(group) for group in subsets(Q | W | R) if safe(bad, group))
    dW, dR = cap - len(W), cap - len(R)
    counts = [0, 0]
    total = 0
    for J in subsets(Q):
        left = {w for w in W if safe(bad, J | {w})}
        entrants = {x for x in R if not safe(bad, J | {x})}
        F = J | left
        assert safe(bad, F)
        assert len(W - left) == price(bad, W, J)
        assert len(entrants) == price(bad, R, J)
        forced = price(bad, J, entrants)
        cost = price(bad, left, entrants)
        assert forced >= len(J) - dR
        assert cost + forced <= price(bad, F, entrants)
        assert len(W - left) >= len(J) - dW
        survived = [set("wxy") <= left | entrants, set("uvx") <= left | entrants]
        assert cost == sum(survived)
        for i, flag in enumerate(survived):
            counts[i] += flag
        total += cost
    den = 2**len(Q)
    assert [Fraction(v, den) for v in counts] == [Fraction(1, 32), Fraction(2, 32)]
    assert Fraction(total, den) == Fraction(3, 32)


def inconsistent():
    # If a requested point is a common neighbour, including its bare
    # edge as a singleton is invalid because the cross edge becomes tipped.
    bad = host(triangles("xwa", "xab"))
    assert frozenset("xwa") in bad
    assert edge("a", "w") not in bad
    # Here a is part of the blocker for x and the centre of a pair for w.
    bad = host(triangles("xwa", "xab", "wac"))
    assert not safe(bad, set("xwa"))
    assert any(set("ab") <= J and set("ac") <= J for J in subsets("abc"))
    assert not any(set("ab") <= J and "a" not in J for J in subsets("abc"))


def rounds():
    links = [[(0, 1), (2, 3), (8, 9)], [(2, 4), (5, 6)], [(0, 7)], [(9, 10), (11, 12)]]
    counts = [0] * len(links)
    active = list(range(len(links)))
    used = set()
    snapshots = []
    while active:
        new = []
        for s in active:
            pair = next((p for p in links[s] if used.isdisjoint(p)), None)
            if pair is not None:
                used.update(pair)
                counts[s] += 1
                new.append(s)
        active = new
        snapshots.append(used.copy())
    assert len(set(counts)) > 1
    for h, points in enumerate(snapshots, 1):
        assert len(points) == 2 * sum(min(h, a) for a in counts)
        for s, a in enumerate(counts):
            if a < h:
                assert all(points.intersection(pair) for pair in links[s])


if __name__ == "__main__":
    split()
    inconsistent()
    rounds()
    print("OK: exact split probabilities, shared x, omission accounts, forbidden overlap, round tails")
