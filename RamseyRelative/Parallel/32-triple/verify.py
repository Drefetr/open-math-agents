"""Independent checks of the finite obstruction certificate, no extension search."""
import json
from itertools import product
from pathlib import Path

from model import build


def mask(vertices):
    return sum(1 << x for x in set(vertices))


def interval(lo, size):
    return ((1 << size)-1) << lo


def bits(s):
    while s:
        x = s & -s
        yield x.bit_length()-1
        s -= x


def check_set(graph, t, size):
    assert t.bit_count() == size
    assert all(not graph[x] & t for x in bits(t))


def full(word):
    return mask(3*int(c)+j for c in word for j in range(3))


def local(cert):
    # Independent verification by branching on the first available vertex.
    # No assumption on the class support of a set after rung deletion.
    edges = [mask(j for j in range(21) if (x//3-j//3) % 7 in (1, 6))
             for x in range(21)]

    def subsets(remaining):
        if not remaining:
            yield 0
            return
        v = next(bits(remaining))
        rest = remaining ^ (1 << v)
        yield from subsets(rest)
        for s in subsets(rest & ~edges[v]):
            yield s | (1 << v)

    intact = set(subsets(interval(0, 21)))
    tops = set(map(full, cert["tops"]))
    avoid = dict(zip(map(full, cert["tops"]), map(full, cert["disjoint"]), strict=True))
    assert len(tops) == 7 and set(avoid.values()) <= tops
    assert all(t in intact and t.bit_count() == 9 and not t & avoid[t] for t in tops)
    assert all(any(not s & ~t for t in avoid) for s in intact)
    edges[0] ^= 1 << 3
    edges[3] ^= 1
    bare = set(subsets(interval(0, 21)))
    assert {s for s in bare if s.bit_count() >= 9} == tops
    assert all(t & mask([0, 3, 12]) for t in tops)
    reachable = {t & mask([0, 3]) for t in tops if not t >> 12 & 1}
    assert reachable == {1, 8}
    words = list(product(reachable, repeat=5))
    assert all(any(w[j-1] == w[j] for j in range(5)) for w in words)
    print("block independent counts intact/bare", len(intact), len(bare),
          "tops", len(tops), "track words blocked", len(words))
    return tops


def verify():
    cert = json.loads(Path(__file__).with_name("certificate.json").read_text())
    tops = local(cert)
    d, g = cert["debt"], cert["gain"]
    assert (d, g) == (3, 2)
    b, k = 105*d, 45*d
    m = 2*b+g
    n, cap = 4*b+2*m, m+k
    host, sides, marked = build(d, g)
    assert len(host) == n+d and len(marked) == 2*d*25
    # Check the ambient markings using common neighbours before deleting D.
    edge_count = 0
    for x, row in enumerate(host):
        for y in bits(row >> (x+1) << (x+1)):
            common = row & host[y]
            assert bool(common) == ((x, y) in marked)
            assert all(not host[z] & common for z in bits(common))
            assert host[y] >> x & 1
            edge_count += 1
    print("finite unforced model n N cap edges marked", n+d, n, cap, edge_count, len(marked))
    # Verify the block decomposition, parity witnesses and disjoint-top map.
    Y = [interval(i*b, b) for i in range(2)]
    U = [interval(4*b+i*m, m) for i in range(2)]
    Z = interval(2*b, 2*b)
    free = set(cert["free_labels"])
    assert free == set(range(2*b, m))
    for i, H in enumerate(sides):
        assert len(H) == n
        for j, r in product(range(d), range(5)):
            start = i*b+105*j+21*r
            for x in range(21):
                adj = mask(start+y for y in range(21) if (x//3-y//3) % 7 in (1, 6))
                assert H[start+x] & Y[i] == adj
                want = adj if x not in (0, 3) else adj ^ (1 << (start+3-x))
                assert H[start+x] & sides[1-i][start+x] & Y[i] == want
            assert host[n+j] & interval(start, 21) == mask(start+x for x in (0, 3, 12))
            for p in (0, 3):
                nxt = i*b+105*j+21*((r+1) % 5)+p
                assert sides[1-i][start+p] >> nxt & 1
        # Check every vertex added to the neutral classes and all forcing sets.
        default = mask(i*b+21*p+x for p in range(5*d) for x in bits(full(cert["default"])))
        assert full(cert["default"]) in tops
        check_set(host, U[i] | default, cap)
        for t in range(m):
            u, v = 4*b+i*m+t, 4*b+(1-i)*m+t
            assert H[u] & (U[i] | Y[i]) == 0
            assert H[u] & U[1-i] == U[1-i] ^ (1 << v)
            assert H[u] & Z == (0 if t in free else 1 << (2*b+t))
            assert host[u] == H[u]
            # A top forcing v, then the common near or the top ruling out t.
            B = H[u] & Y[1-i]
            check_set(host, U[1-i] | B, cap)
            near = (U[i] ^ (1 << u)) | (H[v] & Y[i])
            check_set(H, near, cap-1)
            if t not in free:
                z = 2*b+t
                check_set(H, near | (1 << z), cap)
                # For each charged y, both labels of its assigned edge disappear.
                assert host[z] >> (z ^ 1) & 1
                assert B >> ((1-i)*b+t//2) & 1
        assert 2+2*k+2*b-b+g <= cap
        rows = list(map(mask, cert["pair_rows"]))
        assert rows == [mask([4*b+t, 4*b+m+t]) for t in sorted(free)]
        for s in rows:
            check_set(H, s, 2)
        assert not rows[0] & rows[1]
        # One edit, retaining the free pair and using one more row.
        x, y = cert["one_erasure"][i]
        assert (x, y) == (b*i, b*i+3) and marked[x, y] == i
        edited = H.copy()
        edited[x] ^= 1 << y
        edited[y] ^= 1 << x
        w = mask(cert["extra_row"])
        check_set(edited, w, 6)
        assert all((w >> (j*b)) & interval(0, 21) == mask([0, 3, 12]) for j in range(2))
        assert 2+2*k+2*b-b+g+1 <= cap
        print("sign", i, "forced cross partners", m, "private tops", 2*b,
              "free nears", g, "pair", cert["pair_rows"], "erase", [x, y],
              "add row", cert["extra_row"])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    verify()
