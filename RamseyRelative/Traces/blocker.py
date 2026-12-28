"""Direct finite checks for Blocker.md. Only the Python standard library."""

from itertools import combinations, combinations_with_replacement
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from glue import graph, simple_tf, vertices


def independent(h, s):
    return all(not h[x] & s for x in vertices(s))


def neighbours(h, s):
    ans = 0
    for x in vertices(s):
        ans |= h[x]
    return ans


def components(h):
    remaining = (1 << len(h)) - 1
    while remaining:
        s = remaining & -remaining
        while True:
            bigger = s | neighbours(h, s)
            if bigger == s:
                break
            s = bigger
        yield s
        remaining ^= s


def is_balanced(h, p):
    a = h[next(vertices(p))]
    b = p ^ a
    return (a.bit_count() == b.bit_count() and
            all(h[x] == b for x in vertices(a)) and
            all(h[x] == a for x in vertices(b)))


def blocked(h):
    inds = [s for s in range(1 << len(h)) if independent(h, s)]
    c = max(s.bit_count() for s in inds)
    maxima = [s for s in inds if s.bit_count() == c]
    if any(all(s & m for m in maxima) for s in inds):
        return None
    comps = list(components(h))
    core = sum(p for p in comps if not is_balanced(h, p))
    assert sum(bool(p & core) for p in comps) <= len(h) - 2*c
    for s in inds:
        t = neighbours(h, s)
        assert s.bit_count() <= t.bit_count()
        if s.bit_count() == t.bit_count():
            assert not core & (s | t)
            assert not neighbours(h, s | t) & ~(s | t)
    return c, core


def pairs(seq, c):
    # A pair determines old host adjacency and which old edges must be bare.
    tested = qualifying = actual = 0
    for (a, r), (b, s) in combinations_with_replacement(seq, 2):
        tested += 1
        n = len(a)
        h = tuple(x | y for x, y in zip(a, b))
        common = tuple(x & y for x, y in zip(a, b))
        triangles = []
        need = 0
        invalid = False
        for u in range(n):
            for v in vertices(h[u] >> (u+1) << (u+1)):
                z = h[u] & h[v]
                if not independent(h, z):
                    invalid = True  # K4
                if (common[u] >> v) & 1:
                    if z:
                        invalid = True  # old bare edge is in an old triangle
                elif not z:
                    need |= (1 << u) | (1 << v)
                for w in vertices(z):
                    if w > v:
                        triangles.append((1 << u) | (1 << v) | (1 << w))
        if invalid:
            continue
        safe = [t for t in range(1 << n)
                if independent(common, t) and all(t & p != p for p in triangles)]
        if any(t.bit_count() > c for t in safe):
            continue
        # Both colours are blocked at c. All possible old safe sets fit.
        qualifying += 1
        assert all((p & (r | s)).bit_count() >= 2 for p in triangles)
        for p in components(h):
            if not p & (r | s):
                assert all(not p & tri for tri in triangles)
                assert max((p & t).bit_count() for t in safe) * 2 == p.bit_count()
        # Neighbourhood of the new vertex. Exact checks for K4-freeness,
        # old bare status, and all sets of size c+1 through the new vertex.
        for link in range(1 << n):
            if link & need != need or not independent(common, link):
                continue
            if any(link & p == p for p in triangles):
                continue
            bare_spokes = sum(1 << u for u in vertices(link) if not h[u] & link)
            if any(t.bit_count() == c and not t & bare_spokes
                   and independent(h, t & link) for t in safe):
                continue
            actual += 1
            assert n > 2*c
            for p in components(h):
                if not p & (r | s):
                    assert all(h[x] == common[x] for x in vertices(p))
                    assert is_balanced(h, p)
            if not triangles:
                for x in range(n):
                    assert not (h[x] ^ common[x]) & ~neighbours(
                        common, neighbours(common, common[x]))
    return tested, qualifying, actual


def run():
    tf = failures = 0
    counts = [0, 0, 0]
    for n in range(1, 7):
        edges = list(combinations(range(n), 2))
        groups = {}
        for mask in range(1 << len(edges)):
            h = graph(n, (edges[i] for i in vertices(mask)))
            if not simple_tf(h):
                continue
            tf += 1
            ans = blocked(h)
            if ans is None:
                continue
            failures += 1
            c, core = ans
            groups.setdefault(c, []).append((h, core))
        for c, seq in groups.items():
            tally = pairs(seq, c)
            counts = [x+y for x,y in zip(counts, tally)]
            print(f'n={n} cap={c} blocked={len(seq)} pairs={tally}')
    print(f'triangle-free={tf}, blocked={failures}, paired tests={counts}')
    assert tf == 6228 and failures == 89
    cycle = graph(7, ((x,(x+1)%7) for x in range(7)))
    assert blocked(cycle) == (3, 127)
    print('C7: connected, strictly expanding on independent sets, blocked at cap 3')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    run()
