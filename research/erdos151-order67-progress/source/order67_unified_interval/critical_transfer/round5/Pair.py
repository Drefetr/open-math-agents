"""Two-ended omission checks. Arguments are the seeds and raw Links.cpp output."""
from itertools import product
from hashlib import sha256
from pathlib import Path
import sys

from PairLinks import bits, compatible, data, types

if not __debug__:
    raise RuntimeError("Assertions required")


def check(rows, k, D):
    families = set()
    for row in rows:
        _, d, g, heavy, large = row
        if large.bit_count() > k:
            continue
        if d == 9:
            assert 9-heavy.bit_count() <= 4
            for v in bits(large):
                assert g[v].bit_count() <= 5
                if g[v].bit_count() == 5:
                    assert (g[v] & heavy).bit_count() >= 4
        else:
            assert d == 8
            families.add((8-heavy.bit_count(), large.bit_count(), tuple(sorted(types(row, D)))))
    while True:
        profiles = {(l, f, t) for l, f, options in families for t in options}
        allowed = set()
        viable = set()
        for a, b in product(profiles, repeat=2):
            common = sum(z[0] for z in a[2])
            if a[1]+b[1]-common <= k and compatible(a[2], b[2]):
                allowed.add((a[:2], b[:2], common))
                viable.add(a)
        keep = {(l, f, options) for l, f, options in families
                if all((l, f, t) in viable for t in options)}
        if k < 3 or keep == families:
            break
        families = keep
    print(k, D, len(profiles), sorted(allowed))
    if k == 1:
        assert not allowed
    elif k == 2:
        assert allowed <= {((1, 0), (1, 2), 0), ((1, 2), (1, 0), 0)}
    else:
        assert all(a[0] <= 2 and (a[0] == 1 or b[0] == 1) for a,b,_ in allowed)


def main(src, raw):
    source = Path(src).read_bytes().replace(b"\r\n", b"\n")
    assert sha256(source).hexdigest() == "8e6bafd71376af18acdd2c91489f27a5ee7227054081c1977a6b2ceb8c7e7d5a"
    oriented = Path(raw).read_bytes().replace(b"\r\n", b"\n")
    assert sha256(oriented).hexdigest() == "acc98c56af6d1522684259b77618f6032870e90ffa725e239ffcb347ac7c20e0"
    for m, tests in [(113, [(1, 10), (1, 11), (2, 10), (3, 10)]), (114, [(1, 12)])]:
        rows = list(data(src, raw, m))
        assert all(any(row[1] == d for row in rows) for d in (8, 9))
        for k, D in tests:
            check(rows, k, D)
    for M, a, b, D in [(113,9,16,10), (113,10,15,11), (114,9,16,12)]:
        assert a+b+1 == 26 and 8*a+9*b+D == 2*M
        for h in range(D+1):
            if 8*a-(D-h) > 4*b:
                continue
            if D == 12 and h > 4:
                continue
            assert h <= 4
            assert 2*(D-h)+4 > 4*h
    assert 10*(8-2) > 4*14
    assert 11*8 > 2*(2*11//3) + 3*8 + 12*4
    print("all five obstructions verified")


if __name__ == "__main__":
    main(*sys.argv[1:])
