"""Finite checks for TwoEdits.md. No seed or sender existence is inferred."""
from itertools import combinations_with_replacement, permutations, product
import json
from pathlib import Path

from model import build
from verify import bits, check_set, full, interval, local, mask


def inner():
    """Full unforced gain-zero core, with host-independent covering tops."""
    cert = json.loads(Path(__file__).with_name("certificate.json").read_text())
    tops = local(cert)
    host, sides, marked = build(3, 0)
    n, k = len(host)-3, 765
    assert n == 2520
    assert len(marked) == 150
    # Direct marking check, before any root is deleted.
    for x, row in enumerate(host):
        for y in bits(row >> (x+1) << (x+1)):
            common = row & host[y]
            assert bool(common) == ((x, y) in marked)
            assert all(not host[z] & common for z in bits(common))
    old = interval(0, n)
    Y = [interval(i*315, 315) for i in range(2)]
    U = [interval(1260+i*630, 630) for i in range(2)]
    cover = [0]*n
    default = U[0] | mask(21*j+x for j in range(15) for x in bits(full("246")))
    check_set(host, default, k)
    assert all(not default & mask(e) for e in marked)
    for i, H in enumerate(sides):
        for j in range(15):
            start = 315*i+21*j
            for x in range(21):
                cyclic = mask(start+t for t in range(21) if (x//3-t//3) % 7 in (1, 6))
                assert H[start+x] & Y[i] == cyclic
                if x in (0, 3):
                    cyclic ^= 1 << (start+3-x)
                assert (H[start+x] & sides[1-i][start+x] & Y[i]) == cyclic
            root = n+j//5
            assert host[root] & interval(start, 21) == mask(start+x for x in (0, 3, 12))
            for x in (0, 3):
                track = start+21*((j+1) % 5-j % 5)+x
                assert sides[1-i][start+x] >> track & 1
        # All 630 diagonal choices are private. Verify each of their
        # replacement tops in the actual host as well as the forcing tops.
        for t in range(630):
            u, v = 1260+630*i+t, 1260+630*(1-i)+t
            z = 630+t
            assert H[u] == host[u] and not H[u] & (Y[i] | U[i])
            assert H[u] & U[1-i] == U[1-i] ^ (1 << v)
            assert H[u] & interval(630, 630) == 1 << z
            assert host[z] >> (z ^ 1) & 1
            B = H[u] & Y[1-i]
            assert B >> ((1-i)*315+t//2) & 1
            check_set(host, U[1-i] | B, k)
            P = (U[i] ^ (1 << u)) | (H[v] & Y[i]) | (1 << z)
            check_set(host, P, k)
            cover[(1-i)*315+t//2] = U[1-i] | B
            cover[z] = P
            cover[v] = U[1-i] | B
        # Direct positive check after the proposed erasure. The same row
        # works under either choice, losing a full triple in both systems.
        a, b = cert["one_erasure"][i]
        assert marked[a, b] == i and H[a] >> b & 1
        E = H.copy()
        E[a] ^= 1 << b
        E[b] ^= 1 << a
        row = mask(cert["extra_row"])
        check_set(E, row, 6)
        for offset in (0, 315):
            assert all(row & (t << offset) for t in tops)
        assert 2+315+2*135+1 <= k
    for v, T in enumerate(cover):
        assert T & (1 << v) and T & ~old == 0
        check_set(host, T, k)
    print("inner n N cap", len(host), n, k, "covered vertices", len(cover),
          "replacement tops", 2*630)
    return cert, default, cover, k


def outer(cert, default, cover, k):
    """Check the large outer classes by formula, using actual inner masks."""
    b = len(cover)
    m = 2*b+2
    n = 4*b+2*m
    cap = m+k
    free = [m-2, m-1]
    # Local labels x=0,...,b-1 in each copy. Auxiliary ends 2x,2x+1
    # are distinct opposite-class witnesses even for an inserted pair.
    B = [cover[t//2] for t in range(2*b)] + [default]*2
    for x in range(b):
        assert B[2*x] & B[2*x+1] & (1 << x)
    assert min(m-2, b-k-2) > 0
    assert 2+2*b-b+2*k+len(free) <= cap

    def u(i, t):
        return 4*b+i*m+t

    def class_neighbours(i, t):
        return ((interval(u(1-i, 0), m) ^ (1 << u(1-i, t))) |
                (B[t] << ((1-i)*b)) |
                (1 << (2*b+t) if t < 2*b else 0))

    for t in range(m):
        nears = []
        for i in range(2):
            cls = interval(u(i, 0), m)
            neighbourhood = class_neighbours(i, t)
            assert not neighbourhood & (cls | interval(i*b, b))
            assert neighbourhood & interval((1-i)*b, b) == B[t] << ((1-i)*b)
            P = (cls ^ (1 << u(i, t))) | (B[t] << (i*b))
            assert P.bit_count() == cap-1
            if t < 2*b:
                z = 1 << (2*b+t)
                assert z & neighbourhood and not z & P
                # z has only its mate and its two class contacts.
                assert not P & (1 << (2*b+(t ^ 1)) | mask(u(j, t) for j in range(2)))
            nears.append(P)
        assert not nears[0] & nears[1]
    pair = [[u(i, t) for i in range(2)] for t in free]
    for t, row in zip(free, pair):
        assert not class_neighbours(0, t) & mask(row)
    print("outer unforced n N cap", n+3, n, cap, "near pairs", m, "free rows", pair)
    extra = [x+i*b for i in range(2) for x in cert["extra_row"]]
    print("retained pair, third row", extra)
    # Independent sign flips in the two copies are allowed.
    for signs in product(range(2), repeat=2):
        edits = [[x+i*b for x in cert["one_erasure"][s]] for i, s in enumerate(signs)]
        print("inner signs", *signs, "erase", edits)


def projections():
    """Direct exhaustion on two free and two possible private exception labels.

    After removing the forbidden private singletons, a private label can
    only occur at an end of the erased edge. The two free labels have names
    0,1. Private names 2,3 suffice regardless of the size of the host.
    """
    free = {0, 1}
    nonempty = [set(bits(s)) for s in range(1, 16)]
    counts = {}
    for p, q in permutations(range(4), 2):
        kept = []
        for A, B in product(nonempty, repeat=2):
            if any(a != b and (a, b) != (p, q) for a in A for b in B):
                continue
            if any(len(S) == 1 and S.isdisjoint(free) for S in (A, B)):
                continue
            assert A & free and B & free
            # A repeated singleton in the same coordinate is forbidden by
            # the identical directly missed near. Do not assume any charging.
            kept.append({(side, t) for side, S in enumerate((A, B)) if len(S) == 1 for t in S})
        possible = []
        for size in (2, 3):
            possible.append(sum(all(rows[j].isdisjoint(rows[i])
                                    for i in range(size) for j in range(i))
                                for rows in combinations_with_replacement(kept, size)))
        assert possible[1] == 0 and possible[0] >= 1
        key = (int(p in free), int(q in free))
        entry = (len(kept), *possible)
        assert counts.setdefault(key, entry) == entry
    for key, entry in sorted(counts.items()):
        print("erased endpoints free", *key, "projections/pairs/triples", *entry)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    outer(*inner())
    projections()
