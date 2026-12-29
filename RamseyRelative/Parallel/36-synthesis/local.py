"""Finite checks of the new arguments. No large host is built here."""
from itertools import product


def subsets(n):
    return [frozenset(j for j in range(n) if i >> j & 1) for i in range(1 << n)]


def projection(m):
    """Enumerate both class projections, allowing erasure of edge (0,1)."""
    choices = subsets(m)[1:]
    checked = 0
    for cross in [False, True]:
        pairs = [(a, b) for a in choices for b in choices
                 if all(i == j or (cross and (i, j) == (0, 1)) for i in a for j in b)]
        assert len(pairs) == m + 3 * cross
        for free in subsets(m):
            # Keep only projections in which every singleton label is free.
            valid = [p for p in pairs if all(len(s) > 1 or s <= free for s in p)]
            def charge(p):
                return next(iter(p[0] if len(p[0]) == 1 else p[1]))
            for p, q in product(valid, repeat=2):
                assert charge(p) in free
                if charge(p) == charge(q):
                    assert any(a == b and len(a) == 1 for a, b in zip(p, q))
                checked += 1
    return checked


def switches(d):
    """Number first added vertex 0. Check the per-layer minimum switch loss."""
    for chosen in subsets(d):
        loss = bool(chosen)
        for j in range(1, d):
            # Pick the cheaper occupied shore. A whole forbidden shore is unavailable.
            if j in chosen:
                loss += bool(chosen - {j})
            else:
                loss += 0
        assert loss >= len(chosen)
    return 1 << d


def cap():
    """Enumerate the boundary charges in Contacts, using b0 as zero."""
    n = 0
    # labels 0,1 and 2,3 for the shores, 4 for root, 5 for p
    # new labels 0,1 = e, 2,3 = a, 4,5 = t
    contacts = [{0, 5}, {1, 5}, {0}, {1}, {2, 3}, {2, 3}]
    for boundary in subsets(6):
        x, y = boundary & {0, 1}, boundary & {2, 3}
        if {4, 5} <= boundary or (4 in boundary and x and y):
            continue
        for i, available in enumerate([{0, 2}, {1, 3}, {4, 5}, {4, 5}, {0, 1}, {4, 5}]):
            loss = len(x | y) if i >= 4 else 1 + (i in boundary) + (len(y if i < 2 else x) == 2)
            for added in subsets(6):
                if added <= available and not any(boundary & contacts[j] for j in added):
                    assert len(boundary) + len(added) - loss <= 3
                    n += 1
    return n


def masks():
    edges = 'xy yz xv zv yt uv vw wt tu'.split()
    names = 'xyzuvwt'
    result = {}
    for omit in [None] + edges:
        masks = [''.join(names[i] for i in sorted(s)) for s in subsets(7)]
        masks = [s for s in masks if not any(e != omit and set(e) <= set(s) for e in edges)]
        assert max(map(len, masks)) <= 4
        result[omit] = len(masks)
    assert result['xv'] == 29
    return result


def isolate():
    # Legal cut witnesses on a two-point edgeless exterior at C=5.
    # Only the lower list is nonempty. The two anchors coincide.
    # Exercise duplicated B and K, with both last-row lists empty.
    from pathlib import Path
    import sys
    sys.path.insert(0, str(Path(sys.argv[1]).resolve() / '33-search'))
    from verify import CUT, replay, ranks
    for v, t in ((2, 2), (2, 0)):
        assert replay({'rows': [1, 0, 1, 1, v, 1, t]}, (0, 0), 3, 3, 7, CUT,
                      {0: 1, 2: 1}, ranks(5, CUT), {4: [], 3: [], 2: [3]}) == '+'


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    print('projection pairs including equal', [projection(m) for m in range(2, 9)])
    print('switch subsets', sum(switches(d) for d in range(1, 13)))
    print('boundary charges', cap())
    print('site counts', masks())
    isolate()
    print('duplicated isolates and empty last lists passed')
