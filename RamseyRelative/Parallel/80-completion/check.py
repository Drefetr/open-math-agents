"""Finite regression checks for the explicit slot examples, without dependencies."""

from itertools import combinations, product


def pair(a, b):
    assert a != b
    return tuple(sorted((a, b)))


def example(k):
    # 0,1,2 = x,y,z. 3,4,5 = u,u1,u2. 6,7,8 = v,v1,v2.
    # Blocks starting at 9 give p_s,q_s,r_s,s in that order.
    n = 9 + 8 * k
    edges = set()
    def triangle(*t):
        edges.update(pair(a, b) for a, b in combinations(t, 2))
    triangle(0, 1, 2)
    triangle(0, 2, 3)
    triangle(1, 2, 6)
    triangle(3, 4, 5)
    triangle(6, 7, 8)
    ends = []
    for p in range(9, n, 4):
        triangle(p, p+1, p+2)
        triangle(4, 5, p)
        triangle(p, p+1, p+3)
        ends.append(p+3)
    slots = list(zip(ends[::2], ends[1::2]))
    return n, 6 + 5*k, edges | set(slots), slots


def direct(n, edges, size):
    # Generate constraints by testing all triples. Enumerate all fixed-size sets.
    def clique(t):
        return all(p in edges for p in combinations(t, 2))
    triangles = [t for t in combinations(range(n), 3) if clique(t)]
    bare = edges.difference(*(set(combinations(t, 2)) for t in triangles))
    masks = [sum(1 << x for x in t) for t in list(bare) + triangles]
    result = set()
    for w in combinations(range(n), size):
        bits = sum(1 << x for x in w)
        if all(bits & m != m for m in masks):
            result.add(w)
    return result


def incremental(n, edges, size):
    # Independent test via common neighbours and safe one-vertex extensions.
    nb = [set() for _ in range(n)]
    for a, b in edges:
        nb[a].add(b)
        nb[b].add(a)
    for a, b in edges:
        common = nb[a] & nb[b]
        assert all(nb[c].isdisjoint(common) for c in common)  # K4-free
    def search(w, lo):
        if len(w) == size:
            yield tuple(w)
            return
        for a in range(lo, n - size + len(w) + 1):
            if all((nb[a] & nb[b]) and (nb[a] & nb[b]).isdisjoint(w)
                   for b in w if b in nb[a]):
                yield from search(w + [a], a+1)
    return set(search([], 0))


def check(k):
    n, cap, base, slots = example(k)
    spine = {(0, 1)}
    H = base - spine
    forced = {0, 1, 2, 4, 5, 7, 8}
    forced |= {q for p in range(9, n, 4) for q in (p+1, p+2)}
    expected = {tuple(sorted(forced | set(word))) for word in product(*slots)}
    assert len(expected) == 2**k
    # All over-cap sets of H use exactly the displayed core and one per slot.
    assert direct(n, H, cap+1) == expected == incremental(n, H, cap+1)
    # All edges outside the slots are marked and span one component in the base.
    marked = base - set(slots)
    reach = {0}
    for _ in range(n):
        for a, b in marked:
            if a in reach or b in reach:
                reach.update((a, b))
    assert len(reach) == n

    def verify_bare(edges, new):
        nb = [set() for _ in range(n)]
        for a, b in edges:
            nb[a].add(b)
            nb[b].add(a)
        assert {e for e in edges if nb[e[0]].isdisjoint(nb[e[1]])} == set(slots) | new

    verify_bare(base, set())
    for choice in product(*slots):
        contacts = {pair(0, s) for s in choice}
        verify_bare(base | contacts, contacts)
        edit = H | contacts
        verify_bare(edit, contacts)
        keep = {w for w in expected if set(w).isdisjoint(choice)}
        assert len(keep) == 1
        assert incremental(n, edit, cap+1) == keep
    # Two new pairs off the endpoints of the erased spine.
    repair = {pair(7, slots[0][0]), pair(8, slots[0][1])}
    verify_bare(H | repair, repair)
    for capped in (base, H | repair):
        assert direct(n, capped, cap+1) == incremental(n, capped, cap+1) == set()
    print(f'k={k} n={n} C={cap} witnesses={len(expected)} per_orientation=1 after_matching=0')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    for count in (1, 2):
        check(count)
