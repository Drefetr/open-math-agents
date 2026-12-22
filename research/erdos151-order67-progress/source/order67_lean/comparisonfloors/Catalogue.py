"""Local arithmetic, degree audit and optional full historical overlap replay."""
from collections import Counter
from hashlib import sha256
from itertools import combinations_with_replacement, product
from pathlib import Path
import gzip
import subprocess
import sys

if not __debug__:
    raise SystemExit("Run with assertions enabled")
source = Path(__file__).resolve().parents[2] / "order67_lower"
pins = {
    "Order67LowerFloors.py": "3d60ee3c9d2e528357a54d816c27580891dccce3c353584cc552ad2acd538b99",
    "Order67LowerCatalogue.py": "1d570621722c5706f766006fd8b4b22239343beafa98d74cf92b72ef8cdc90bc",
    "Order67LowerOverlap.py": "c1202d25ebbe57c07728c53cdfe3c989fb42547b6dc92ab7b6296c8f16d4602f",
    "Order67LowerOverlap.cpp": "c0245d8158d9c4fa70a838428e015c5370fd506161affa87486cabdf8d9f934a",
    "Ramseygraphs_3_10_31_e73.g6": "f0f94ba375231e56c36ed3c56460f2bd3e9815e2b8f71100fdf7891f621b087d",
    "Ramseygraphs_3_10_32_e81.g6.gz": "17973f8fa745158a5fa8fdfd0b8d66a0a6961bbab5bf8ed4c747b32b072bfaeb",
    "verification/catalogue.log": "802c5e9b576df017f10ed1898bac5fdfe5b73f410ba93eb7c3e1fb7c6e1b6d59",
}
for name, expected in pins.items():
    assert sha256((source / name).read_bytes()).hexdigest() == expected, name
sys.path.insert(0, str(source))
from Order67LowerFloors import propagate
from Order67LowerOverlap import FILE31, FILE32, initial


def check48():
    T = propagate({})
    assert T[10][39] == 117 and T[11][48] == 179
    assert (39-2*2)*117-39*105 == 0
    c39 = [d*d+T[9][38-d]-2*d-105 for d in range(11)]
    assert min(c39) == 0 and [d for d, c in enumerate(c39) if not c] == [5, 6]
    assert 2*117 == 6*39
    assert (48-2*4)*179-48*149 == 8
    C = [d*d+T[10][47-d]-4*d-149 for d in range(12)]
    assert {d: c for d, c in enumerate(C) if c <= 8} == {5: 5, 6: 1, 7: 0, 8: 0, 9: 5}
    D = {d: 179-T[10][47-d] for d in range(5, 10)}
    assert D == {5: 30, 6: 41, 7: 51, 8: 62, 9: 70}
    assert 3*6+2*7 > D[5] and 6*7 > D[6]
    # No bound on t is imposed beyond the deficiency budget.
    for h in (0, 1):
        for f in range(2, 9-5*h):
            U = 8-f-5*h
            t = 2*179-7*48+f-2*h-U
            assert t == 14+2*f+3*h
            # A six has no tight neighbour, and every neighbour of a six
            # has zero tight neighbours. Bound tight counts at other vertices.
            r = {6: 0, 7: 2, 8: 6, 9: 7}
            for d in (7, 8, 9):
                for p in combinations_with_replacement(range(7, 10), d):
                    if sum(p) <= D[d]:
                        assert p.count(8) <= r[d]
            # A six has b >= 1 neighbours of degree six. With f=2 it cannot see an eight.
            if f == 2:
                assert 6 + 4*7 + 8 > D[6]
            for d in (8, 9):
                if (d == 8 and f == 2) or (d == 9 and not h):
                    continue
                for p in combinations_with_replacement(range(6, 10), d):
                    if 6 in p and p.count(9) <= h-(d == 9) and sum(p) <= D[d]-(d == 8):
                        assert sum(r[j] for j in p) < (d-6)*t
            # Neighbour types around a seven touching at least one six.
            rows = [(b, c, j) for b, c, j in product(range(1, f), range(U+1), range(h+1))
                    if b+c+j <= 7 and c+2*j <= 2+b and 14-2*b+3*c+5*j >= t]
            if rows:
                assert not h and all(c >= 2*b for b, c, j in rows)
                assert 2*(6*f-(f*f)//2) > 3*U
    # One nine and no sixes. Every non-neighbour tight eight needs 26
    # incidences of type eight, attaining all local maxima simultaneously.
    assert 2*179-7*48-2 == 20 and 20-(8-5) == 17
    assert D[9]-7*9 == 7 and D[8]-7*8-2 == 4
    assert 5*7+8+9 > D[7]
    assert 2*(20-1-6) == 3*3+3*5+2
    assert 3*(17-7) > 4*7
    print("48/179, cap 11: degrees outside {7,8} eliminated by the local bounds in Catalogue.md")


def graph(line, n):
    assert line[0] == 63+n and len(line) == 1+(n*(n-1)//2+5)//6
    assert all(63 <= c <= 126 for c in line)
    g = [0]*n
    k = 0
    for i in range(n):
        for j in range(i):
            if ((line[1+k//6]-63) >> (5-k%6)) & 1:
                g[i] |= 1 << j
                g[j] |= 1 << i
            k += 1
    return g


def census():
    initial()
    T = propagate({})
    endpoint_count = Counter()
    for n, m, data in [(31, 73, FILE31.read_bytes()), (32, 81, gzip.decompress(FILE32.read_bytes()))]:
        assert T[9][n] == m and m-T[9][n-1] == n-24
        assert m+1 < T[9][n+1]
        hist = Counter()
        for line in data.splitlines():
            g = graph(line, n)
            ds = [v.bit_count() for v in g]
            assert sum(ds) == 2*m and max(ds) <= m-T[9][n-1]
            assert all(not (x >> j & 1 and x & g[j]) for x in g for j in range(n))
            hist[min(ds), max(ds)] += 1
            if n == 32 and max(ds) <= 6:
                endpoint_count[sum(any(i != j and (x & y).bit_count() >= 3
                                       for j, y in enumerate(g)) for i, x in enumerate(g))] += 1
        if n == 31:
            assert hist == {(3, 5): 42, (3, 6): 1708, (4, 6): 907}
        else:
            assert hist == {(4, 6): 3092, (4, 7): 3500}
        print(n, m, sorted(hist.items()))
    assert endpoint_count == {28: 69, 30: 1028, 32: 1995}
    assert all((g-5)*(g-4) > 2*(g-1) for g in range(9, 40))
    print("32/81, maximum degree <= 6, codegree >= 3 endpoints", sorted(endpoint_count.items()))


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--overlap"]):
        raise SystemExit("usage: python3 -B Catalogue.py [--overlap]")
    check48()
    census()
    if sys.argv[1:]:
        # Capture both streams together. Unbuffered Python preserves the interleaving.
        result = subprocess.run([sys.executable, "-u", "-B", str(source / "Order67LowerOverlap.py")],
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=True)
        assert result.stdout == (source / "verification/catalogue.log").read_bytes()
        print("Historical validity, inequivalence, overlap and propagation replay matched catalogue.log")
