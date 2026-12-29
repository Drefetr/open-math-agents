"""Exhaustive abstract controls and optional replay of pinned 21 fixtures. Python 3."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
import sys


def bits(x):
    while x:
        yield (x & -x).bit_length() - 1
        x &= x - 1


def subsets(x):
    t = x
    while True:
        yield t
        if not t:
            return
        t = (t - 1) & x


def independent(g, x):
    return all(not x & g[i] for i in bits(x))


def graph(n, edges):
    a = [0] * n
    for i, j in edges:
        a[i] |= 1 << j
        a[j] |= 1 << i
    return a


SITES = 'xyzuvwt'
EDGES = [(SITES.index(i), SITES.index(j)) for i, j in 'xy yz zv yt uv vw wt tu'.split()]
SITE = graph(7, EDGES)
MASKS = [s for s in range(128) if independent(SITE, s)]


def direct(g, deck, rows):
    """Independent oracle, using just the site graph and full trace lists."""
    if any(not independent(g, v) for v in rows) or any(rows[i] & rows[j] for i, j in EDGES):
        return False
    for mask in MASKS:
        k = mask.bit_count()
        if k >= 2:
            union = 0
            for i in bits(mask):
                union |= rows[i]
            if any(not i & union for i in deck[k-2]):
                return False
    return True


def uncoloured(g, deck, a, z, y, B, K):
    top, near, low = deck
    return (not (B & K or y & (a | z)) and independent(g, y)
            and all(i & B and i & K for i in top)
            and all(i & (a | B) and (i & K or (i & a and i & z and i & y)) for i in near)
            and all(i & (a | z | K) for i in low))


def colourings(g, support, duplicate):
    """Pairs of rows by component flips. K isolates are always duplicated."""
    if not support:
        yield 0, 0
        return
    left, right = support & -support, 0
    todo = left
    while todo:
        v = todo & -todo
        todo ^= v
        adj = g[v.bit_length()-1] & support
        if adj & (left if v & left else right):
            return
        todo |= adj & ~(left | right)
        if v & left:
            right |= adj
        else:
            left |= adj
    choices = [(left, left)] if duplicate and not right else [(left, right), (right, left)]
    for u, w in colourings(g, support ^ (left | right), duplicate):
        for l, r in choices:
            yield u | l, w | r


def complete(g, deck, a, z, y, B, K):
    if not uncoloured(g, deck, a, z, y, B, K):
        return None
    active = [i for i in deck[0] if not i & y]
    pair = next(((v, t) for v, t in colourings(g, B, False)
                 if not (v & z or y & t) and all(i & v for i in active)), None)
    if pair is None:
        return None
    v, t = pair
    for u, w in colourings(g, K, True):
        if all(i & u and i & w for i in active):
            return a, y, z, u, v, w, t
    return None


def edge_rows(g, a, z, q, r, y, extra):
    Q, R = 1 << q, 1 << r
    return a, y, z, g[q] & ~R, g[r] & ~Q, Q | (z & ~g[q]), R | extra


def residual(g, deck, a, z, q, r, y, extra):
    """Exact test for the adjacent edge, allowing both the Y and T lists."""
    Q, R = 1 << q, 1 << r
    top, near, low = deck
    out = g[q] | g[r]
    assert Q & g[r] and R & z and not (R & a or Q & (a | z))
    assert independent(g, y) and not y & (a | z)
    assert independent(g, extra) and not extra & (out | z | y)
    w = Q | (z & ~g[q])
    return (all(i & y or (not i & (Q | R) and i & w) for i in top)
            and all(i & out or i & extra for i in near)
            and all(i & out or (i & (a | extra) and i & (z | y)) for i in low))


def instances(n):
    P = (1 << n) - 1
    pairs = list(combinations(range(n), 2))
    for e in range(1 << len(pairs)):
        g = graph(n, [pairs[i] for i in bits(e)])
        if not all(independent(g, u) for u in g):
            continue
        inds = [u for u in range(P+1) if independent(g, u)]
        b = max(map(int.bit_count, inds))
        if b < 3:
            continue
        deck = [[i for i in inds if i.bit_count() == b-k] for k in range(3)]
        roots = [a for a in inds if all(i & a for i in deck[0])]
        for a, z in product(roots, repeat=2):
            if all(i & (a | z) for i in deck[1]):
                yield P, g, deck, inds, a, z


def abstract():
    assert [sum(s.bit_count() == k for s in MASKS) for k in range(8)] == [1,7,13,7,1,0,0,0]
    assert all(independent(SITE, u) for u in SITE)
    for k in range(5):
        print('masks', k, *sorted(''.join(SITES[i] for i in bits(s)) or '-'
                                  for s in MASKS if s.bit_count() == k))
    # Compare sets of feasible (Y,B,K) before and after normalization.
    # The first set allows *every* way to duplicate individual labels.
    for n in (3, 4):
        count = Counter()
        for P, g, deck, inds, a, z in instances(n):
            count['anchors'] += 1
            for y in subsets(P & ~(a | z)):
                if y not in inds:
                    continue
                raw = set()
                for v, t in product(inds, repeat=2):
                    if v & z or t & y:
                        continue
                    B = v | t
                    allowed = [i for i in inds if not i & B]
                    for u, w in product(allowed, repeat=2):
                        count['tuples'] += 1
                        if direct(g, deck, (a, y, z, u, v, w, t)):
                            raw.add((B, u | w))
                flipped = set()
                for B in subsets(P):
                    for K in subsets(P ^ B):
                        count['supports'] += 1
                        rows = complete(g, deck, a, z, y, B, K)
                        if rows:
                            assert direct(g, deck, rows)
                            flipped.add((B, K))
                assert raw == flipped
                count['feasible'] += len(raw)
        print('support', n, dict(count))
    # All ordered adjacent centres, all legal Y and extra T contacts.
    for n in (4, 5):
        count = Counter()
        for P, g, deck, inds, a, z in instances(n):
            outside = P & ~(a | z)
            for r in bits(z & ~a):
                for q in bits(g[r] & outside):
                    for y in inds:
                        if y & ~outside:
                            continue
                        for extra in subsets(P & ~(g[q] | g[r] | z | y)):
                            if extra not in inds:
                                continue
                            rows = edge_rows(g, a, z, q, r, y, extra)
                            ok = direct(g, deck, rows)
                            assert ok == residual(g, deck, a, z, q, r, y, extra)
                            count['tested'] += 1
                            if ok:
                                count['feasible'] += 1
                                if extra and not direct(g, deck, rows[:-1] + (1 << r,)):
                                    count['extra_matters'] += 1
        print('edge', n, dict(count))


# Witnesses indexed by sign and the link used at x. No search on the input.
CENTRES = [
    {2: (18, 44), 3: (15, 41), 4: (12, 19), 5: (8, 14)},
    {2: (11, 35), 3: (6, 38), 4: (11, 7), 5: (6, 10)},
]
PINS = {
    'host.py': '886d176ff4adc47d8ab4635bd7cedd3039bd6d26cd61ca43f8770ace3a30deda',
    'inputs/edge.json': '90f2f5ce2e3402bcc9622a24fddb4ffe5d460f1420cf03ca06412e0ab78d7fd7',
    'inputs/overlap.json': '8f4b99204c5199d8329ce56f19b655b0dbdbd7b4c9aebd5bf827a159033a1874',
    'inputs/pair.json': '617d1196e6110f73af70f1b8337bceee9b1f939ce22319f696296d62e03a6583',
    'inputs/cycle5.json': '0881d8b4b8a5c929d6fd161400eecb8386ffe2228d02a3b75a95130c51dbe77f',
}


def fixtures(directory):
    for p, digest in PINS.items():
        assert sha256((directory / p).read_bytes()).hexdigest() == digest
    sys.path.insert(0, str(directory.resolve()))
    from host import read_host, safe_sets
    for fn, forced in [('edge', [60, 61]), ('overlap', [60, 61]),
                       ('pair', [157, 158]), ('cycle5', list(range(60, 65)))]:
        h = read_host(json.loads((directory / 'inputs' / (fn+'.json')).read_bytes()))
        assert h['shores'] == [(2, 3), (4, 5)]
        P, b = h['P'], h['cap']-1
        for s, (g, _, H) in enumerate(h['sides']):
            deck = [list(safe_sets(g, [], P, b-i)) for i in range(3)]
            support = sum(1 << i for i in forced)
            assert all(g[i] & (1 << j) for i, j in zip(forced, forced[1:]+forced[:1]))
            if fn != 'cycle5':
                assert all(i & support for i in deck[0])
            print(fn, s, 'ranks', *map(len, deck), 'forced', *forced)
            for x, (q, r) in CENTRES[s].items():
                a, z = H[x] & P, H[x ^ 1] & P
                # Singleton projections force the edge or entire odd cycle.
                projections = {i & ~(a | z) for i in deck[0]}
                assert all(1 << j in projections for j in forced)
                assert residual(g, deck, a, z, q, r, 1 << q, 0)
                assert all(i & (g[q] | g[r]) for i in deck[2])
                assert all(not (i >> r & 1) for i in deck[0])
                rows = edge_rows(g, a, z, q, r, 1 << q, 0)
                assert not any(t & ~P for t in rows) and direct(g, deck, rows)
                _, y, _, u, v, w, t = rows
                B, K = v | t, u | w
                assert not independent(g, B) and not independent(g, K)
                replay = complete(g, deck, a, z, y, B, K)
                assert replay and direct(g, deck, replay)
                print(' x q r', x, q, r, 'B K', B.bit_count(), K.bit_count(),
                      'q-tops', sum(bool(i >> q & 1) for i in deck[0]))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    if len(sys.argv) == 1:
        abstract()
    elif len(sys.argv) == 2:
        fixtures(Path(sys.argv[1]))
    else:
        raise SystemExit('usage: checks.py [path/to/21-search]')
