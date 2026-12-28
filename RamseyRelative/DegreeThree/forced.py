"""Check both permitted spoke orientations and the odd-cycle forcing rule."""
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations

from examples import verify, free, mask, simple_tf, vertices


def replace_spokes(h, star):
    """Replace just the edges at the distinguished vertex, numbered zero."""
    return (star,) + tuple((h[u] & ~1) | ((star >> u) & 1) for u in range(1, len(h)))


def core(r):
    # Use the original small part. The optional completed variant is not used.
    with redirect_stdout(StringIO()):
        (g, (red,blue)), _ = verify(r)
    X, Y = mask(range(1,4)), mask(range(4,7))
    assert red[0] == X and blue[0] == Y and g[0] == X | Y
    n = len(g)
    c = 3*r + 4
    groups = [mask(range(i, i+r)) for i in range(7,n,r)]
    P,D = sum(groups[:3]),sum(groups[3:])
    blocks = [1 << i for i in range(7)] + groups
    # Each group is independent with identical neighbourhoods. A maximum must
    # take an entire group whenever it meets one. T retains all these groups.
    choices = [sum(blocks[i] for i in vertices(s)) for s in range(1 << len(blocks))]
    orientations = []
    failures = 0
    for assignment in range(64):
        R = assignment << 1
        B = R ^ g[0]
        sides = (replace_spokes(red,R), replace_spokes(blue,B))
        if not all(simple_tf(h) for h in sides):
            continue
        orientations.append((R,B))
        for i,h in enumerate(sides):
            assert all(len({h[u] for u in vertices(m)}) == 1 for m in groups)
            T = ((1 << n)-1) ^ (1 | h[0])
            assert all(not m & ~T for m in groups)
            ind = [s for s in choices if free(h,s)]
            assert max(s.bit_count() for s in ind) == c
            assert all(s & 1 for s in ind if s.bit_count() == c)
            inside = [s for s in ind if not s & ~T]
            assert max(s.bit_count() for s in inside) == c-1
            maxima = [s for s in inside if s.bit_count() == c-1]
            assert maxima == [(g[0] ^ h[0]) | (D,P)[i]]
            A = {u:h[u]&T for u in vertices(h[0])}
            candidates = [A[u]|A[w] for u,w in combinations(A,2)]
            candidates += [A[u] | (g[0]&g[u]&T) for u in A if g[0]&g[u]]
            assert len(candidates) == len(set(candidates)) == 6
            for candidate in candidates:
                assert candidate & maxima[0]
                assert not free(h,candidate)
                failures += 1
    assert set(orientations) == {(X,Y),(Y,X)}
    assert failures == 24
    print(f'r={r}: 64 orientations, 2 good, H ranks {c}, unique T maxima of size '
          f'{c-1}, {failures} failed independent-candidate tests')
    return failures


def odd_cycle(n):
    """Mark edge i from i to i+1. Vertex 0 is the root."""
    full = (1 << n) - 1
    alternating = sum(1 << i for i in range(0,n,2))
    labels = []
    for s in range(1 << n):
        shifted = (s>>1) | ((s&1) << (n-1))
        labels.append((s,s&shifted,full ^ (s|shifted)))
    valid = forced = 0
    for marking in range(1 << n):
        # A monochromatic triangle would have two equal endpoint labels
        # and that same edge mark. Check both colours.
        solutions = [s for s,ones,zeros in labels
                     if not (marking & ones or (full ^ marking) & zeros)]
        assert solutions
        valid += len(solutions)
        if marking in (alternating, full ^ alternating):
            assert all((s ^ marking) & 1 for s in solutions)
            forced += 1
    assert forced == 2
    print(f'Cycle {n}: {1<<n} markings, {1<<(2*n)} labelling tests, '
          f'{valid} valid pairs, {forced} alternating root checks')
    return valid


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    assert sum(core(r) for r in (1,4)) == 48
    lengths = (5,7,9)
    total = sum(odd_cycle(n) for n in lengths)
    print('Totals: 128 spoke assignments, 4 good, 48 candidate failures,',
          sum(1<<n for n in lengths), 'cycle markings,',
          sum(1<<(2*n) for n in lengths), 'labelling tests,',
          total, 'valid pairs, 6 alternating root checks')
