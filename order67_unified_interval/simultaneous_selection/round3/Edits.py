"""Necessary conditions on the minimum-positive orientation."""

# Indexed by the number of changed crossings, then changed AA edges.
# These maxima are verified in Board.py. At 7, a separate component of
# size 2 costs at most 1 on top of the size-5 bound.
CAP = {5:(3,3,4), 6:(3,3,5), 7:(4,4,6)}


def reason(e0,e,c0,c,n,p,q):
    """First reason for exclusion, or '' if not excluded by this screen."""
    assert 0 <= c <= c0 <= 9 and (n==0) == (c==0)
    assert e0 >= e and (e0-e)%2 == 0
    i,d = (e0-e)//2,c0-c
    assert 0 <= p <= i <= 3 and 0 <= q <= d
    if c:
        if n == 1 and i == p == 2 and d-q == 1 and q <= 1:
            return 'shared-negative'
        return ''
    if d == 1:
        return 'isolated-crossing'
    if i and p == i and i > (d-q)**2//4:
        return 'positive-chords'
    if i and p == 0 and i > d*d//4:
        return 'negative-chords'
    if d <= 4:
        return 'split' if p+q > i//2 + d//2 else ''
    if d <= 7:
        assert i <= 2
        return 'board' if p+q > CAP[d][i] else ''
    assert i == 0
    return 'star' if q > d-2 else ''
