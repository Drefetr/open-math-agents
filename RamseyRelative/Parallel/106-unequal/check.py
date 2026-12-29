"""Direct tests of the graph traces and two independent rank intervals."""
from itertools import combinations
from pathlib import Path
from degree_dp import ceilings

HERE = Path(__file__).resolve().parent


def trace_input():
    # Ordered pairs and extra rows, numbered from zero.
    data = [
        (33, 57, [43], [50]),
        (25, 31, [28], [39, 50]),
        (36, 45, [50], [28]),
        (14, 15, [17], [1, 29]),
        (4, 55, [9, 17], [1]),
        (0, 53, [43], [1, 17]),
        (3, 12, [17], [1]),
    ]

    def mask(xs):
        return sum(1 << v for v in xs)

    rows = (HERE/'graph60.txt').read_text().splitlines()
    assert len(rows) == 60 and all(len(row) == 60 for row in rows)
    g = [int(row[::-1], 2) for row in rows]
    for x, row in enumerate(g):
        assert not row >> x & 1
        for y in range(60):
            if row >> y & 1:
                assert g[y] >> x & 1 and not row & g[y]

    def independent(m):
        return not any(row & m for x, row in enumerate(g) if m >> x & 1)

    def exists(m, k):
        if k == 0:
            return True
        if m.bit_count() < k:
            return False
        # Group candidates into cliques, then branch on the last member.
        todo = m
        order = []
        color = 0
        while todo:
            color += 1
            pool = todo
            while pool:
                x = pool.bit_length()-1
                todo ^= 1 << x
                if color >= k:
                    order.append(x)
                pool &= g[x] & todo
        for x in reversed(order):
            m ^= 1 << x
            if exists(m & ~g[x], k-1):
                return True
        return False

    vertices = (1 << 60)-1
    assert not exists(vertices, 13)
    for h in range(1, 8):
        pairs = [(u,v) for u,v,_,_ in data[:h]]
        drop_u = mask(u for u,_,_,_ in data[h:])
        drop_v = mask(v for _,v,_,_ in data[h:])
        y = mask([1,17,28,43,50]) | drop_u
        ends = mask(v for pair in pairs for v in pair)
        assert ends.bit_count() == 2*h and y.bit_count() == 12-h
        assert not ends & y and independent(y)
        for i, (u,v,r,s) in enumerate(data[:h]):
            assert g[u] & (y | ends) == 1 << v
            assert g[v] & (y | ends) == 1 << u
            aux = (mask(r) | drop_v, mask(s) | drop_u)
            assert not aux[0] & aux[1]
            free = vertices & ~(ends | g[u] | g[v])
            for t, row in enumerate(aux):
                assert independent(row) and not row & ~free
                test = free & ~row
                for j, pair in enumerate(pairs):
                    if i != j:
                        slot = t if i < j else 1-t
                        assert not row & g[pair[1-slot]]
                        test |= 1 << pair[slot]
                assert not exists(test, 11)
    print('60 points, cap 12, 56 induced trace bounds at cap 10')


def lower():
    seeds = {12:60}
    for line in (HERE/'graphs.txt').read_text().splitlines():
        n, r, *_ = map(int, line.split())
        seeds[r] = n
    assert seeds == {12:60, 24:159, 26:176, 28:193, 29:200, 30:210, 31:220}
    t = [0, 0, 0, 8]
    for r in range(4, 143):
        step = max(t[-1]+4, seeds.get(r, 0))
        for p in range(3, r//2+1):
            step = max(step, t[p]+t[r-p]+p+1)
        t.append(step)
    return t


def direct(r, n):
    # Relax all f <= 44 at once by increasing f to 44.
    assert n > 5*r
    for f in range(44, max(44, 2*r-6)+1):
        d = n-f
        if d > 6*r:
            continue
        p = 2*d-6*r
        if f > 44:
            for s in range((f+1)//2, r-2):
                t = (s-8)//2+1
                cost = t*(p+6*(s-r+2))-3*t*(t-1)
                if cost <= s*r:
                    break
            else:
                continue
        for a in range(1, r-1):
            for c in range(a, r-1):
                if 3*(a+c) < p:
                    continue
                for x, y in ((a, c), (c, a)):
                    t = max(0, (x-8)//4+1)
                    cost = t*(d-a-c+4*(x-r))-6*t*(t-1)
                    if r == 18:
                        # Two estimates on the same number of vertices
                        # with more than j contacts into the target row.
                        g = d-a-c
                        cost = sum(max(0, 2*g-4*r+4*(x-r+1-2*j),
                                       g+4*(x-r-3*j) if 4*j+8 <= x else 0)
                                   for j in range((x-8)//3+1))
                    if cost > x*(r-y):
                        break
                else:
                    raise AssertionError((r,n,f,a,c))


def gaps():
    # The earlier two-layer order-58 exposure, restricted at each shift.
    pairs = [(0,4), (1,5), (16,45), (17,46), (19,53), (43,56)]
    def joins(x, y):
        diff = (y-x) % 29
        if x//29 != y//29:
            return diff in (0,2,3,5)
        return min(diff,29-diff) in ((4,6,7,9), (4,6,13,14))[x//29]
    for t in range(1,6):
        edges = pairs[:t+1]
        anchors = [2,3,18,44,54,55] + [u for u,_ in pairs[t+1:]]
        assert len(anchors) == 11-t
        pts = sorted(anchors + [x for pair in edges for x in pair])
        assert len(set(pts)) == 13+t
        assert [(x,y) for x,y in combinations(pts,2) if joins(x,y)] == edges
    print('58 points, all five shifted exposures')
    # 89 (4) at k=10. For b >= 16 use s >= 3.
    for b in (15,16):
        m, s = b-10, (b-10)//2
        n = (71 if b == 15 else 79)
        margin = m*(n+1-3*b)+2*s*(b-1)-s*(s+1)-(b-1)*(b-2)
        assert margin > 0
        print('89 (4) margin', b, margin)
    # Lower margin from s=3 is 15*b-180, increasing.
    assert 15*16-180 > 0
    assert 60+60+2*7+5 == 139 > 2*62+13


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    trace_input()
    gaps()
    t = lower()
    hi = [0]+list(ceilings(18))
    assert hi[9] <= 44
    assert all(s+s*s//(s-7) <= 44 for s in range(10,15))
    for b in range(12,19):
        assert t[b+12] >= hi[b]+76
        print('rank, upper, shifted lower', b, hi[b], t[b+12])
    for b in range(19,112):
        direct(b, max(t[b], t[b+12]-75))
    assert all(t[b+12] >= hi[b]+77 for b in range(12,18))
    margins = []
    for b in range(18,112):
        n = max(t[b], t[b+12]-76)
        direct(b,n)
        margins.append(3*n - 19*b - 16)
    assert min(margins) > 0
    print("gain 77: no residual in 18..111, least path margin", min(margins))
    assert all(t[b] > 8*b-12 for b in range(112,143))
    assert t[31]+32 >= 8*31
    print('no residual in 19..111, 31 starting ranks for the tail')


if __name__ == '__main__':
    main()
