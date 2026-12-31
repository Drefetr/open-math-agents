"""Finite checks of the restoration step, not the asymptotic existence bound."""
from itertools import combinations
from cut_rewiring import edge, safe
from marked_depth import nb, marks


def patterns():
    # Small auxiliary graph with a directly verified restoration property.
    p = 13
    full = (1 << p)-1
    neighbors = [sum(1 << ((i+d) % p) for d in (1, -1, 5, -5)) for i in range(p)]
    reach = [0]
    for s in range(1, full+1):
        reach.append(reach[s & (s-1)] | neighbors[(s & -s).bit_length()-1])
    assert all(not (neighbors[i] & reach[neighbors[i]]) for i in range(p))
    count = 0
    for s in range(full+1):
        allowed = full ^ reach[s]
        t = allowed
        while True:
            if s or t:
                # Worst site count at fixed occupied indices. Each colour
                # charges one unseen group per missed index.
                for a, b in ((1, 1), (1, 2), (2, 7)):
                    j = a*s.bit_count()+b*t.bit_count()
                    assert ((s and j+p-reach[s].bit_count() <= a*p)
                            or (t and j+p-reach[t].bit_count() <= b*p))
                count += 1
            if not t:
                break
            t = (t-1) & allowed
    return count


def module(t):
    tips = set(range(6, 6+t))
    v = set(range(6)) | tips
    # 0=w, 1=z. Arms 1-2-3 and 1-4-5.
    e = {edge(0, 1), edge(1, 2), edge(2, 3), edge(1, 4), edge(4, 5)}
    e.update(edge(x, y) for x in (0, 1) for y in tips)
    choices = safe(v, e)
    top = max(map(len, choices))
    assert top == t+3
    assert set.union(set(), *(u for u in choices if len(u) == top)) == v
    group = {0} | tips
    for leaf in (3, 5):
        row = group | {leaf}
        assert row in choices
        blockers = {b for b in e if b <= row} | {frozenset({leaf})}
        assert all(0 in b for b in blockers if b & group)
        assert max(len(u) for u in choices if not any(b <= u for b in blockers)) == top-1
        # If any selected site sees the group, it sees the entire star.
        a, b = max(v)+1, max(v)+2
        f = e | {edge(a, x) for x in row} | {edge(b, leaf)}
        assert marks(v | {a, b}, f)-marks(v, e) == {edge(a, x) for x in group}
        for s in safe(v | {a, b}, f):
            if b in s or a in s:
                u = s & v
                restored = u if a in s else u-{0}
                assert restored in choices
                assert not any(z <= restored for z in blockers)


def split_edge():
    # Edge 01, tip 2. Private contacts 3,4. Sites 5,6 see opposite ends.
    v = set(range(7))
    e = {edge(i, j) for tri in [(0, 1, 2), (0, 3, 5), (1, 4, 6)]
         for i, j in combinations(tri, 2)}
    # Give the two old row edges their original tips.
    v.update([7, 8])
    for x, y, z in [(0, 3, 7), (1, 4, 8)]:
        e.update([edge(x, z), edge(y, z)])
    old = v-{5, 6}
    assert {0, 1, 3, 4} in safe(old, {b for b in e if b <= old})
    # Sites should both see BOTH private points.
    e.update([edge(5, 4), edge(6, 3)])
    assert {0, 1, 5, 6} in safe(v, e)
    assert {0, 1} <= nb(e, 5) | nb(e, 6)


if __name__ == '__main__':
    print('Occupied site patterns checked:', patterns())
    for size in (2, 3, 5):
        module(size)
    split_edge()
    print('Grouped star and split-edge regression passed')
