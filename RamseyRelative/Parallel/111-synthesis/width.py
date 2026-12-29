"""Right traces on 66 points and the integer controls of Width.md."""
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


DATA = [
    (3, 12, (13, 41), (15, 64)),
    (16, 27, (15, 25), (10,)),
    (34, 40, (25,), (2,)),
    (53, 60, (10,), (25,)),
    (43, 46, (10,), (2,)),
    (18, 49, (10,), (2,)),
    (50, 58, (5, 8, 10), (2, 24)),
]
ANCHORS = (2, 10, 13, 15, 25, 59)


def mask(vertices):
    return sum(1 << v for v in vertices)


def traces():
    base = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1]
    file = base/"107-balanced"/"kolodyazhny66.g6"
    data = [ord(c)-63 for c in file.read_text().strip()]
    assert data[:4] == [63, 0, 1, 2] and all(0 <= c < 64 for c in data)
    bits = "".join(format(c, "06b") for c in data[4:])
    assert len(bits) == 2148 and bits[2145:] == "000"
    g, idx = [0]*66, 0
    for v in range(66):
        for u in range(v):
            if bits[idx] == "1":
                g[u] |= 1 << v
                g[v] |= 1 << u
            idx += 1

    def independent(points):
        return all(not row & points for i, row in enumerate(g) if points >> i & 1)

    def reaches(points, k):
        # Split by the largest selected label. Stop only on cardinality.
        if k == 0:
            return True
        while points.bit_count() >= k:
            v = points.bit_length()-1
            points ^= 1 << v
            if reaches(points & ~g[v], k-1):
                return True
        return False

    vertices = (1 << 66)-1
    assert sum(r.bit_count() for r in g) == 840
    assert all(independent(r) for r in g)
    assert not reaches(vertices, 14)
    checks = 0
    for h in range(1, 8):
        pairs = [r[:2] for r in DATA[:h]]
        ends = mask(v for pair in pairs for v in pair)
        drop = [mask(r[j] for r in DATA[h:]) for j in range(2)]
        anchors = mask(ANCHORS) | drop[0]
        assert ends.bit_count() == 2*h and anchors.bit_count() == 13-h
        assert not anchors & ends and independent(anchors)
        for i, (u, v, r, s) in enumerate(DATA[:h]):
            assert g[u] & (ends | anchors) == 1 << v
            assert g[v] & (ends | anchors) == 1 << u
            rows = (mask(r) | drop[1], mask(s) | drop[0])
            assert not rows[0] & rows[1]
            free = vertices & ~(ends | g[u] | g[v])
            for t, row in enumerate(rows):
                assert independent(row) and not row & ~free
                test = free & ~row
                for j, pair in enumerate(pairs):
                    if j != i:
                        offered = t ^ (j < i)
                        assert not row & g[pair[1-offered]]
                        test |= 1 << pair[offered]
                assert not reaches(test, 12)
                checks += 1
    assert checks == 56
    print("Order 66, cap 13, widths 1 through 7,", checks, "right tests at cap 11")


# 59, 104, 106 and 108 provide these positive graph inputs.
SEEDS = {3: 8, 4: 13, 5: 17, 6: 22, 7: 27, 8: 35, 9: 39, 10: 45,
         11: 52, 12: 60, 13: 66, 23: 150, 24: 159, 26: 176,
         28: 193, 29: 200, 30: 210, 31: 220}
SMALL = (0, 2, 5, 8, 13, 18, 23, 29, 36, 43, 51, 59)


def lower(limit):
    order = [0]*(limit+1)
    prepared = [0]*(limit+1)
    order[3] = SEEDS[3]
    for n in range(4, limit+1):
        mid = n//2
        splits = set(range(3, min(32, mid+1)))
        splits.update(range(max(3, mid-8), mid+1))
        for h in range(1, n.bit_length()):
            for base in (24, 26, 28, 29, 30, 31):
                i = min(base << h, n-(base << h))
                if i >= 3:
                    splits.add(i)
        prepared[n] = order[n-1]+4
        for i in splits:
            j = n-i
            assert 3 <= i <= j
            prepared[n] = max(prepared[n], order[i]+order[j]+i+1)
            if i >= 4:
                prepared[n] = max(prepared[n], prepared[i]+prepared[j]+i+2)
        order[n] = max(SEEDS.get(n, 0), prepared[n])
    return order


def residual(s, k):
    if s <= k+1:
        return SMALL[s]
    if s >= 2*k-1:
        return 2*s
    return s + s*s//(s-k+1)


def finite(b, h, n):
    """Test both orientations of the largest pair at the weakest viable D."""
    p, k = h-1, 13-h
    assert n > (2*p-1)*b - (p-1)**2
    candidates = []
    for s in range(b-p+1):
        d0 = n-residual(s, k)
        private = 2*d0-2*p*b
        if d0 > 2*p*b-p*(p-1):
            continue
        incoming = sum(max(0, private + 2*p*(s-b+p-1-d))
                       for d in range((s-k)//2+1))
        if incoming <= b*s:
            candidates.append(d0)
    if not candidates:
        return
    D = min(candidates)
    P = 2*D-2*p*b

    def possible(x, y):
        cost = 0
        for d in range((x-k)//3+1):
            general = D-x-y+2*(p-1)*(x-b-p*d) if (p+1)*d <= x-k else 0
            specific = P-x-y+2*(p-1)*(x-b+p-2-2*d)
            cost += max(0, general, specific)
        return cost <= x*(b-y)

    for x in range(1, b-p+2):
        for y in range(max(1, (P+p-1)//p-x), x+1):
            assert not (possible(x, y) and possible(y, x)), (b, h, n, D, x, y)


def main():
    traces()
    table = lower(26004)
    # h, slope numerator and denominator, tail start, shifted tail, cut.
    cases = [(3, 6, 1, 40, 40, 19), (4, 7, 1, 46, 33, 26),
             (5, 17, 2, 235, 201, 125), (6, 10, 1, 1855, 1822, 1822),
             (7, 34, 3, 13002, 12844, 12844)]
    for h, a, c, start, shifted, cut in cases:
        k = 13-h
        maximum = max(residual(s, k) for s in range(2*k-1))
        assert maximum == {3: 60, 4: 51, 5: 43, 6: 36, 7: 30}[h]
        assert all(c*table[b] > a*b for b in range(start, 2*start))
        for b in range(cut, start):
            n = max(table[b], table[b+13]-(78+h))
            if b >= shifted:
                assert c*n > a*b
            else:
                finite(b, h, n)
        print("m", 64+h, "width", h, "ordinary tail", start,
              "shifted tail", shifted, "cut excluded from", cut)


if __name__ == "__main__":
    main()
