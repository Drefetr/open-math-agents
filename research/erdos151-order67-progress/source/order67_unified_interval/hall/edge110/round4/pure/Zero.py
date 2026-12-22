"""Check the order-25 zero-bare case. Read Weighted.cpp 0 105 output on stdin."""
from itertools import combinations, product
from sys import stdin

if not __debug__:
    raise ValueError("Enable assertions")


def weighted(stream):
    rows = {}
    for line in stream:
        key, *h = line.split()
        if key == 'H':
            c, *p = map(int, h)
            assert sum(p) == 42 and c == sum(i*n for i, n in enumerate(p))
            assert c <= 105
            # No clipping correction possible if the final class is empty.
            if not p[4] and c != 105:
                continue
            assert c == 105 and p[4] <= 1
            pop = tuple(p)
            assert pop not in rows
            rows[pop] = set()
        elif int(key) == 1 and c == 105:
            for v in range(p[4]+1):
                root = tuple(map(int, h)) + (v,)
                q = sum(root)
                w = sum(i*n for i, n in enumerate(root))
                if w >= 11 + q:
                    rows[pop].add(root)
    assert len(rows) == 11
    large = {p for p in rows if sum(p[:3]) >= 21}
    assert large == {(0, 0, 21, 21, 0), (0, 0, 22, 19, 1)}
    rest = {p: rows[p] for p in rows if p not in large and rows[p]}
    assert all(p[1] > 0 for p in rows if p not in large)
    assert rest == {(0, 1, 19, 22, 0): {(0, 0, 6, 3, 0)},
                    (0, 2, 17, 23, 0): {(0, 1, 4, 4, 0)}}
    return rest


F = range(4)
U = range(4, 7)
V = range(7, 10)


def passes(edges, n, cap):
    triangles = [set(t) for t in combinations(range(n), 3)
                 if all(e in edges for e in combinations(t, 2))]
    # Reject a triangle-free (cap+1)-set. K4 is checked by construction.
    for s in combinations(range(n), cap+1):
        vertices = set(s)
        if not any(t <= vertices for t in triangles):
            return False
    return True


def groups(leaves, d):
    base = {(0, 1), (0, 2), (0, 3), (1, 2)}
    if leaves == 2:
        base.add((1, 3))
    for masks in product(range(8), repeat=3):
        if any(list(part) != sorted(part) for part in (masks[:d], masks[d:])):
            continue
        edges = base | {(0, 4+i) for i in range(d)}
        edges |= {(j+1, i+4) for i, mask in enumerate(masks)
                  for j in range(3) if mask >> j & 1}
        if any(all(e in edges for e in combinations(t, 2))
               for t in combinations(range(7), 4)):
            continue
        if passes(edges, 7, 5):
            yield edges


def compatible(a, b, omit=None):
    edges = a | {(x, y+3) for x, y in b if y >= 4}
    for u, v in product(U, V):
        if (u, v) == omit:
            continue
        common = [x for x in F if (x, u) in edges and (x, v) in edges]
        if not any(e in edges for e in combinations(common, 2)):
            edges.add((u, v))
    return passes(edges, 10, 6)


def check(leaves):
    one, two = (list(groups(leaves, d)) for d in (1, 2))
    uv = [(i, j) for i in range(len(one)) for j in range(i+1)
          if compatible(one[i], one[j])]
    possible = {i for pair in uv for i in pair}
    mats = {(i, v): {k for k, group in enumerate(two)
                     if compatible(one[i], group, (4, v))}
            for i in possible for v in (7, 8)}
    left = sum(len(mats[i, v] & mats[j, 15-v])
               for i, j in uv for v in (7, 8))
    return len(one), len(two), len(uv), left


if __name__ == '__main__':
    for pop, roots in weighted(stdin).items():
        print('population', *pop, 'one sees', *next(iter(roots)))
    for leaves, expected in ((1, (45, 32, 0, 0)), (2, (63, 36, 17, 0))):
        result = check(leaves)
        print('leaf edges', leaves, 'single double pairs survivors', *result)
        assert result == expected
