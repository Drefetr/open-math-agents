"""Necessary edit counts at the unique retained exterior marked vertex."""


def xrequirements(i, p, c, d, q):
    """Lower bounds (positive, negative, total) at x. See Mixed.md."""
    assert 0 <= p <= i <= 2 and 5 <= c <= c + d <= 9 and 0 <= q <= d
    if not d:
        return 0, 0, 0
    if q == d:
        lo = int(i > 0 and not p)
        hi = min(d, i - 2 * p)
        assert lo <= hi  # checked on the route input
        def chords(r):
            return (d-r+c-4)//(c-3)
        return lo, chords(hi), lo + chords(lo)
    if d == 1:  # q=0
        if not i:
            return 1, 0, 1
        if p == i:
            return 0, 1, 1
        return 0, 0, 1
    if (d, i, p, q) in ((2, 2, 2, 0), (2, 1, 1, 1)):
        return 0, 2, 2
    if (d, i, p, q) == (2, 2, 0, 1):
        return 1, 0, 2
    if not i and 2*q > d:
        return 0, 0, 1
    return 0, 0, 0
