"""Check large incidences at light roots of an embedded order-25 witness.

Run with the output of ../round3/Seeds.py as sole argument. Uses integers only.
"""
import hashlib
from collections import Counter
from itertools import product
from pathlib import Path
import sys

DIGEST = "8e6bafd71376af18acdd2c91489f27a5ee7227054081c1977a6b2ceb8c7e7d5a"
ALL = 255
if not __debug__:
    raise RuntimeError("Assertions required")


def bits(q):
    while q:
        j = q & -q
        yield j.bit_length()-1
        q ^= j


def subsets(q):
    sub = q
    while True:
        yield sub
        if not sub:
            break
        sub = (sub-1) & q


def data(src):
    s = Path(src).read_bytes().replace(b"\r\n", b"\n")
    assert hashlib.sha256(s).hexdigest() == DIGEST
    for line in s.splitlines():
        n, *nums = map(int, line.split())
        if n != 8:
            continue
        g = nums[:8]
        m, _, must, cnt, *paths = nums[8:]
        assert len(paths) == cnt and not (must & ~m)
        yield g, m, must, paths


def peel(g, m, f, area, large=None):
    z = area & ~m
    while True:
        old = z
        for i in bits(area & ~f & ~z):
            if g[i] & z:
                z |= 1 << i
        if large:
            for i, d in large.items():
                if area & (1 << i) and (g[i] & z).bit_count() >= d-8:
                    z |= 1 << i
        if old == z:
            return z


def needed(g, m, f, paths, large=None):
    # Minimum required excess outside the closed light neighbourhood.
    need = 0
    for path in paths:
        z = peel(g, m, f, ALL ^ path, large)
        size = z.bit_count()
        if size > 4:
            return 21
        cost = 0
        for i in bits(z):
            deg = large[i] if large and i in large else 8 + ((m >> i) & 1)
            cost += deg - 1 - g[i].bit_count()
        saving = max(size*r - max(0, r-2*(r*r//3)) for r in range(5-size))
        need = max(need, cost-saving)
    return need


def enumerate_rows(src):
    total = Counter()
    incidence = Counter()
    for g, m, must, paths in data(src):
        total["seeds"] += 1
        for ext in subsets(m ^ must):
            f = must | ext
            if not f:
                continue
            total["large marking"] += 1
            limit = min(14, 20-needed(g, m, f, paths))
            base = m.bit_count()+f.bit_count()
            if base > limit:
                continue
            total["passes budget at tens"] += 1
            slots = list(bits(f))
            others = [ALL ^ g[i] ^ (1 << i) for i in slots]
            need = [peel(g, m, f, u).bit_count() for u in others]
            if max(need) > 3:
                continue
            total["passes star at tens"] += 1
            domains = [range(10, min(12,13-r)+1) for r in need]
            for deg in product(*domains):
                weight = base + sum(d-10 for d in deg)
                if weight > limit:
                    continue
                big = dict(zip(slots, deg))
                if weight + needed(g, m, f, paths, big) > 20:
                    continue
                if any(peel(g, m, f, u, big).bit_count() > 13-d
                       for u, d in zip(others, deg)):
                    continue
                total["degree assignments"] += 1
                for i, u, d in zip(slots, others, deg):
                    p = g[i].bit_count()
                    j = (g[i] & m).bit_count()
                    a = (g[i] & f).bit_count()
                    b = (u & f).bit_count()
                    incidence[d,p,j,a,b] += 1
    return total, incidence


def main(src):
    total, incidence = enumerate_rows(src)
    for what, n in total.items():
        print(what, n)
    print("degree,p,j,incidences,min_common_large,min_other_large,min_further_large")
    for d in range(10,13):
        for p in range(2,5):
            for j in range(p+1):
                rows = {(a,b): n for (z,k,l,a,b),n in incidence.items() if (z,k,l)==(d,p,j)}
                print(d,p,j,sum(rows.values()), min((a for a,b in rows),default="-"),
                      min((b for a,b in rows),default="-"),
                      min((a+b for a,b in rows),default="-"),sep=",")
                if p == 4 and j < (3 if d == 10 else 2):
                    assert not rows
                if (p,j) == (2,0):
                    assert not rows if d == 10 else all(b >= 2 for a,b in rows)
                if (p,j) in {(2,1), (4,2), (4,3)}:
                    assert all(b >= 1 for a,b in rows)
    assert total["degree assignments"] == 101854


if __name__ == "__main__":
    main(sys.argv[1])
