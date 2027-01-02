"""Finite checks for ContactSwitches.md, with assertions enabled."""
from functools import lru_cache
from itertools import combinations, product

from cut_rewiring import edge, conflicts, safe, powers


def independent_rank(v, e):
    index = {x: 1 << j for j, x in enumerate(sorted(v))}
    adj = {index[x]: sum(index[y] for y in v if edge(x, y) in e) for x in v}
    assert all(not (adj[index[x]] & adj[index[y]]) for x, y in e)

    @lru_cache(None)
    def best(bits):
        if not bits:
            return 0
        a = bits & -bits
        return max(best(bits-a), 1+best((bits-a) & ~adj[a]))

    return best(sum(index.values()))


def control(p):
    d = list(range(1, p+1))
    y = list(range(p+1, 2*p+1))
    z = list(range(2*p+1, 3*p+1))
    b = [3*p+1, 3*p+2]
    n = 3*p+3
    e = {edge(x, w) for x in z for w in b}
    for j in range(p):
        e.update([edge(0, d[j]), edge(d[j], y[j]), edge(d[j], z[j])])
    for a, c in combinations(y, 2):
        e.update([edge(a, n), edge(n, n+1), edge(n+1, c)])
        n += 2
    v = set(range(n))
    cap = p*(p-1)//2 + p + 2
    assert independent_rank(v, e) == cap
    good = 0
    for bits in product(range(2), repeat=p):
        out = {p for p in e if 0 not in p}
        for j, bit in enumerate(bits):
            out.add(edge(bit*n, y[j]))
            out.add(edge((1-bit)*n, d[j]))
        wins = min(sum(bits), p-sum(bits)) >= 2
        assert independent_rank(v | {n}, out) == cap + (not wins)
        good += wins
    print('Matching width', p, 'successful assignments', good)


def mixed():
    # Two triangles at 0, one has a second tip. Include a bare neighbour.
    v = set(range(8))
    w = v - {0}
    e = {edge(0, j) for j in range(1, 6)}
    e |= {edge(1, 2), edge(3, 4), edge(1, 6), edge(2, 6), edge(5, 7)}
    neigh = {j: {k for k in v if edge(j, k) in e} for j in v}
    link = neigh[0]
    old = safe(v, e)
    cap = max(map(len, old))
    tops = [t for t in old if len(t) == cap]
    blocks = [edge(1, 2), edge(3, 4), frozenset({5})]
    marks = e - conflicts(v, e)
    g = sum(0 in p for p in marks)
    frozen = {p for p in e if 0 not in p}
    tested = losses = 0
    for veto in powers(w):
        if any(0 in t and not t & veto for t in tops):
            continue
        for bits in product(range(2), repeat=len(veto)):
            col = dict(zip(sorted(veto), bits))
            if any(col[a] == col[b] for a, b in e if a in veto and b in veto):
                continue
            if any(len({col[x] for x in veto if neigh[x] & b}) > 1
                   for b in blocks if not b & veto):
                continue
            out = frozen.copy()
            bill = -g
            for s in range(2):
                ys = {x for x in veto if col[x] == s}
                row = (link - set().union(*(neigh[x] for x in ys))) | ys
                bill += sum(bool(neigh[x] & row) for x in row)
                out.update(edge(x, s*8) for x in row)
            bad = conflicts(v | {8}, out)
            lost = len(marks & frozen & bad)
            assert len(out - bad) - len(marks) == bill - lost
            assert all(not all(edge(a, b) in out for a, b in combinations(q, 2))
                       for q in combinations(v | {8}, 4))
            excess = [t for t in safe(v | {8}, out) if len(t) == cap+1]
            expected = [t | {s} for t in tops if 0 not in t for s in (0, 8)
                        if not any(b <= t | {s} for b in bad)]
            assert set(excess) == set(expected)
            for t in excess:
                side = int(8 in t)
                assert all(col[x] != side for x in veto & t)
                assert all(any(col[x] == side and neigh[x] & b for x in veto)
                           for b in blocks if b <= t)
            tested += 1
            losses += bool(lost)
    assert tested and losses
    print('Mixed assignments', tested, 'with support loss', losses)


def deleted_link():
    from marked_chords import ring
    vertices, e = ring(False)
    good = 0
    original = safe(vertices, e)
    cap = max(map(len, original))
    marks = e - conflicts(vertices, e)
    for v in vertices:
        link = {x for x in vertices if edge(v, x) in e}
        h = {p for p in e if v not in p}
        old = safe(vertices-{v}, h)
        persistent = h - conflicts(vertices-{v}, h)
        for i in link:
            if edge(v, i) not in marks:
                continue
            for stars in powers(link):
                if i not in stars or any(edge(v, x) not in marks for x in stars):
                    continue
                if any(p <= stars for p in persistent):
                    continue
                y = link - stars
                assert all(t & y for t in old if len(t) == cap)
                a = {t for t in old if len(t) == cap-1 and not t & (y | {i})}
                b = {t-{v} for t in original if len(t) == cap and v in t
                     and not t & (y | {i}) and t-{v} in old}
                assert a == b
                assert all(t | {i} not in old for t in a)
                good += len(a)
    assert good
    print('Double selections projected from original maxima', good)


if __name__ == '__main__':
    for size in range(3, 6):
        control(size)
    mixed()
    deleted_link()
