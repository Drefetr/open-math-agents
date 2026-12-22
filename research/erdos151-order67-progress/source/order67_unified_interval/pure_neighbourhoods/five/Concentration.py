"""Clipped contacts for the two presentations in Concentration.md."""
from itertools import combinations_with_replacement

def rows(r):
    for roots in combinations_with_replacement(range(10, 14), r):
        total = sum(roots)
        demand = sum((61, 73, 82, 93)[d-10] for d in roots)
        t = total-4*r
        k, a = divmod(t, 10)
        multi = 13*t-((10-a)*k*k + a*(k+1)**2)
        for p in range(18, r+11):
            xmax = total-9*r + 4*(p-r)
            if xmax < 67:
                continue
            hmax = min(43, xmax-29)
            supply = 2*r*(r-1) + 16*r + 4*(hmax-p) + multi
            if demand <= supply:
                yield p, total, xmax-67, 10*r-t

if __name__ == "__main__":
    if not __debug__: raise RuntimeError("Enable assertions")
    print("r  cases  max_degree_sum  max_shortfall  max_missing")
    for r in range(8, 12):
        cases = list(rows(r))
        assert all(p == r+10 for p, *_ in cases)
        maxima = tuple(map(max, list(zip(*cases))[1:]))
        print(r, len(cases), *maxima)
        assert maxima == ((104,5,13),(112,4,18),(120,3,23),(127,1,28))[r-8]
