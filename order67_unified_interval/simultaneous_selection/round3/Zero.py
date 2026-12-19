"""A charged deletion bound for completed successors of original H=33.

Run with python3 -B Zero.py. The two orientations use this test separately.
"""
from collections import Counter
import csv
from functools import cache
import gzip
from itertools import product
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "active_contacts"))
from contacts import CAP, budget
from deletion_rows import F12, phi

if not __debug__:
    raise RuntimeError("Enable assertions")

G = phi(1)
assert G[18] == 84
assert min(G[w-1] - G[w] for w in range(1, 19)) == 58


def exact(a, w, p, q):
    # The first argument counts deletions for which the vertex survives.
    return -((a-p-q)*G[w] + p*G[w-2] + q*G[w-1])


def pure(a, L, price, b, p):
    row = exact(a, 2*b, p, 0) + price*p
    if p == 0:
        return row
    n = a-p
    delta = F12[25-b] - F12[24-b]
    reverse = max(0, 2*n-budget(a, b, p))
    return row - 2*((2*delta-18)*n + L + 8*p + 2*reverse)


@cache
def pure_bounds(a, L, price):
    # At most eight zero contacts at a>=27. Use thirteen at a=26.
    # A permutation of any admissible pure population has this form.
    loose, hit = {}, {}
    for b in range(6, 14):
        key = (max(0, b-9), (13-b) % 2)
        best = max(pure(a, L, price, b, p)
                   for p in range(1, 1+CAP.get(b, b)))
        hit[key] = max(hit.get(key, best), best)
        loose[key] = max(hit[key], loose.get(key, best), pure(a, L, price, b, 0))
    table = {(0, 0): 0}
    out = {}
    for j in range(1, 68-a):
        step = loose if j <= (8 if a >= 27 else 13) else hit
        new = {}
        for (x, odd), val in table.items():
            for (y, bit), coef in step.items():
                key = (x+y, odd ^ bit)
                val2 = val+coef
                if val2 > new.get(key, -10**9):
                    new[key] = val2
        table = new
        if j >= 65-a:
            out[j] = table
    return out


@cache
def mixed_bounds(a, c, support, r, price):
    if support == 0:
        assert c == r == 0
        return {0: 0}
    if support == 1:
        assert 5 <= c <= 9
        degrees = (c,)
    else:
        assert support == 2 and c == 9
        degrees = (5, 6)
    best = {}
    for bare in product(*(range(max(0, 6-h), 14-h) for h in degrees)):
        if sum(b < 6 for b in bare) != r:
            continue
        odd = sum(13-b-h for b, h in zip(bare, degrees)) % 2
        val = 0
        for b, h in zip(bare, degrees):
            q = h-int(support == 2)
            val += max(exact(a, 2*b+h, p, q) + price*p for p in range(b+1))
        best[odd] = max(best.get(odd, val), val)
    assert best
    return best


@cache
def scores(H, a, E, D, e, c, support):
    u, r = D-e-c, 67-a-H
    L = 2*u + e + c
    assert 26 <= a <= 32 and 16 <= E <= e <= 22 and u >= 0 and 0 <= r <= support <= 2
    P = 67-a-support
    upper = [10**9]*(4*P+1)
    for price in (96, 116):
        active = -(a-1)*(84*a+58*L) - 58*(8*a+e) - price*(5*a-D)
        active += 8*(2*u+c)
        mixed = mixed_bounds(a, c, support, r, price)
        pure_dp = pure_bounds(a, L, price)[P]
        for x in range(len(upper)):
            # Odd total deficiency, since 67*13 is odd.
            top = max((z + pure_dp.get((x, 1 ^ (u % 2) ^ bit), -10**9)
                       for bit, z in mixed.items()))
            upper[x] = min(upper[x], active+top)
    return tuple(upper)


@cache
def floor(H, a, E, D, e, c, support, minimum=0):
    bounds = scores(H, a, E, D, e, c, support)
    return next(x for x, v in enumerate(bounds) if x >= minimum and v >= 0)


def check_local():
    """Check the numerical deductions of the zero-contact and active bounds."""
    exceptional = set()
    for a in range(27, 33):
        for e in range(16, 23, 2):
            for B in range(a-23, (a-e)//2+1):
                d = B-(a-23)
                assert d in (0, 1)
                # U has 2B members, each with 8 marked neighbours. At most
                # d of those neighbours have marked inner degree eight.
                if (8-d)*2*B > 4*e:
                    continue
                assert (a, e, B) in {(27, 16, 4), (27, 18, 4)}
                exceptional.add(e)
                for j in range(e+1):
                    # j nines with four neighbours in U.
                    assert 3*e+j < 16*B or 4*j > 3*(e-j)
    assert exceptional == {16, 18}

    for a in range(26, 33):
        for b in range(6):
            for h in range(8, 14-b):
                for q in range(8, h+1):
                    for p in range(b+1):
                        w = 2*b+h
                        debit = 18-w-(q-8)
                        assert debit == 2*(13-b-h)+h-q
                        actual = exact(a-1, w, p, q) + 2*(b-p)*debit
                        for price in (96, 116):
                            bound = -(a-1)*(84+58*(18-w))-58*q-price*b+8*debit
                            assert actual+price*(p-b) <= bound


def replay():
    check_local()
    with (ROOT / "simultaneous_selection/transition/Original5.csv").open() as f:
        parents = {row["id"] for row in csv.DictReader(f) if row["outcome"] == "open"}
    records = {}
    with gzip.open(ROOT / "integration/Latest.csv.gz", "rt") as f:
        for row in csv.DictReader(f):
            key = tuple(int(row[k]) for k in ("H", "a", "E", "D", "e"))
            records[key] = max(records.get(key, 0), int(row["Xmax"]))
    changes, before, after = Counter(), {}, {}
    double, keys, revised = Counter(), {}, {}
    with gzip.open(ROOT / "integration/Transport.csv.gz", "rt") as f:
        for row in csv.DictReader(f):
            if row["id"] not in parents:
                continue
            H,a,E,D,e,c,s,K,d,x,y = (int(row[k]) for k in
                ("H","a","E","D","e","c","support","reverseH","reverseD","minX","reverseMinX"))
            R = 67-a-H
            S = 67-a-K
            pair = []
            for h,t,z in [(H,D,x), (K,d,y)]:
                key = (h,a,E,t,e,c,s)
                lo = floor(*key, z)
                hi = records[key[:5]]
                assert lo <= hi
                keys[key+(z,)] = lo,hi
                pair.append(max(z, lo))
            X,Y = pair
            gaps = (2*(x-E)-124-7*R, 2*(y-E)-124-7*S)
            adj = (2*(X-E)-124-7*R, 2*(Y-E)-124-7*S)
            assert min(adj)>0, (row, pair)
            if gaps == (0,0):
                double[H] += 1
            changes[X>x,Y>y] += 1
            t = R+S
            before[t] = min(before.get(t, 999), x+y-2*E)
            after[t] = min(after.get(t, 999), X+Y-2*E)
            for r, z in [(R,X),(S,Y)]:
                revised[r] = min(revised.get(r, 999), z-E)
    assert len(parents) == 119 and len(keys) == 1088
    assert changes == {(True, True): 91228, (False, True): 30627,
                       (True, False): 8984, (False, False): 5090}
    assert before == dict(enumerate((124, 130, 132, 136, 138)))
    assert after == dict(enumerate((126, 132, 134, 141, 144)))
    assert double == {40: 85, 37: 1}
    assert revised == {0: 63, 1: 67, 2: 72}
    print('Endpoint keys including old floor', len(keys))
    print('Rows improving (forward, reverse)', changes)
    print('Minima by inactive count', revised)
    print('Paired minima before and after', before, after)
    print('Old double equalities', double)
    print('Endpoint, new lower bound, score at old floor')
    for D in range(18,22):
        key = (40,27,18,D,18,0,0)
        assert floor(*key, 80) == 63+D
        print(key, floor(*key, 80), scores(*key)[80])
    key = (37,28,16,25,16,9,2)
    assert floor(*key, 85) == 88
    print(key, floor(*key, 85), scores(*key)[85])
    gap = min(hi-lo for lo,hi in keys.values())
    assert gap == 5
    print('Minimum Xmax minus new lower bound', gap)


if __name__ == "__main__":
    replay()
