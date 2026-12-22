"""Check numerical inputs of Sparse.md against Links.cpp and the eleven census."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Assertions required")


def census():
    src = Path(__file__).resolve().parents[3] / "order67_exclude45/residual11_exc.txt"
    blob = src.read_bytes().replace(b"\r\n", b"\n")
    assert sha256(blob).hexdigest() == "79a3940a54df6b9b96455d74e075d03688181db685a2401d76761e2e09d8ef6e"
    codes = [int(line.split()[1]) for line in blob.splitlines()]
    assert len(codes) == 1001
    least = [c for c in codes if c.bit_count() <= 25]
    assert least == [27941767754717384]
    c, = least
    assert c.bit_count() == 25

    def edge(a, b):
        return c >> (b*(b-1)//2+a) & 1

    triangles = sum(edge(a,b)*edge(a,d)*edge(b,d) for a,b,d in combinations(range(11),3))
    assert triangles == 10
    print("eleven exceptions, min edges, multiplicity, triangles", len(codes), 25, 1, triangles)


def light(src):
    seen = Counter()
    for line in Path(src).read_text().splitlines():
        m, d, *row = map(int, line.split())
        if d != 8:
            continue
        seen[m] += 1
        assert len(row) == 8
        light = [v for v in row if v < 1000]
        assert len(light) <= 3
        assert sum(v//100 % 10 for v in row) <= 24
        for v in light:
            p = v//100
            assert p == v//10 % 10
            assert p == 3 or p == 2 and len(light) == 1
    assert set(seen) == {108, 109, 110}
    print("light rows", sorted(seen.items()))


def arithmetic():
    for m in (108, 109, 110):
        for h in range(13):
            l = 25-h
            for ll in range(3*l//2+1):
                e = m-8*l+ll
                if h < 12:
                    assert e <= 24
                    continue
                q = (3*l-2*ll)//4
                t = m+1-12*l+3*ll-q
                assert e <= 25 and t >= 4*e-88
    print("numerical implications verified")


if __name__ == "__main__":
    census()
    light(sys.argv[1])
    arithmetic()
