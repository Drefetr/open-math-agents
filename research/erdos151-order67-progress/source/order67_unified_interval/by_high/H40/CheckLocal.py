"""Optional exact check of all private-group cap lookups in Local.md."""
from itertools import product

if not __debug__:
    raise RuntimeError("enable assertions")

TABLE = {
    8: (17, [21,27,40]),
    9: (13, [18,26,30,45]),
    10: (8, [24,30,33,35,40]),
    11: (5, [22,26,33]),
}

def cap(d, z):
    n, k = TABLE[d]
    return -1 if n < z else k[min(n-z, len(k)-1)]

def check():
    for d,floor in ((9,29),(10,35)):
        assert min(max(q,2*q-cap(d,40-q)) for q in range(41) if cap(d,40-q)>=0)==floor
    for d, s in [(9,16),(9,15),(10,15),(10,14),(10,13),(10,12),(11,10)]:
        cases = 0
        for q, w in product(range(41), range(5*d-s+1)):
            if q > w or w > 2*q:
                continue
            p = 2*q-w
            zero, one, two = [cap(d,40-q+f)-p for f in (0,1,2)]
            if zero < 0:
                continue
            cases += 1
            if (d,s) == (9,16):
                assert q == w == 29 and one < 0 and zero <= 1
            if (d,s) == (9,15):
                if one >= 0:
                    assert q == w == 30 and one == 0 and two < 0
                if zero >= 3:
                    assert q == w == 30
            if (d,s) == (10,15):
                assert one < 0 and zero == 0
            if (d,s) == (10,14):
                assert one < 0 and (zero < 2 or q == w == 36)
            if (d,s) in [(10,13),(10,12)]:
                if 40-p >= 5:
                    assert q <= 36 and two < 0 and one <= 1
                if q <= 35:
                    assert zero < 16-s
                elif q == 36:
                    assert 2*(40-p) < 50-3*s
                else:
                    assert 3*(40-p) < 50-3*s
            if (d,s) == (11,10):
                assert q >= 37 and p >= 29
        assert cases
    for g in (0,1,2):
        for ell in range(17):
            assert 34-g > cap(9,4+g+ell) or ell <= 6-g
    print("Local private-group bounds verified")

if __name__ == '__main__':
    check()
