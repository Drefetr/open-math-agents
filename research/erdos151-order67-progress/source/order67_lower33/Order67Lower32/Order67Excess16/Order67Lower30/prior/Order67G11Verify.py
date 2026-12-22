"""Independent integer replay of the fixed-weight certificates.

Run python Order67G11Verify.py to check all files, or pass named JSON files.
The Lean proofs separately connect each comparison to the graph definitions.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
WEIGHTS = {14: [50, 45, 42, 39, 37], 15: [50, 46, 43, 39, 32], 16: [50, 46, 43, 39, 32]}
LEGACY = [21550, 22750, 24060, 25160, 26200, 28350]
LINK = {(7, 4): 9, (8, 5): 11, (8, 4): 12}


def triangle_rows():
    """Check each Lean elementary witness, including the first impossible order."""
    src = (ROOT / "Order67Generalisation11TriangleData.lean").read_text("utf-8-sig")
    out = {0: [0]}
    for s in range(1, 14):
        prev, row = out[s - 1], [0]
        block = src.split(f"def rows{s} : List Row := [", 1)[1].split("]", 1)[0]
        triples = re.findall(r"⟨(none|some \d+),(\d+),(\d+)⟩", block)
        assert triples and len(triples) == block.count("⟨")
        for n, (f, p, c) in enumerate(triples, 1):
            p, c = int(p), int(c)
            assert 2 * p < n
            costs = [d*d + prev[n - 1 - d] - p*d
                     for d in range(min(s, n-1) + 1) if n - 1 - d < len(prev)]
            if f == "none":
                assert not costs and n == len(triples)
                continue
            f = int(f.split()[1])
            if f:
                assert costs and c <= min(costs)
                assert (n - 2*p)*(f - 1) < n*c
            assert (2*f > s*n) == (n == len(triples))
            if n != len(triples):
                row.append(f)
        out[s] = row
    return out


def natural(x):
    return max(0, x)


def contacts(s, n, d, b):
    caps = [0]
    for j in range(1, s + 2):
        z = caps[-1] + j + 1
        caps.append(z - (j*z) % 2)
    budget = max(2*(s + 2 + (j > 1))*(s + 1 - d - j) + 2*b*j + (d-b)*caps[j]
                 for j in range(1, s + 2 - d))
    return natural(4*natural(n - 1 - d) - budget)


def profiles(s, n):
    """All linkProfile rows, including the empty link. Match Nat subtraction."""
    for d in range(s + 1):
        for b in range(min(d, 13) + 1):
            h = d - b
            charge = 2*((d - 1)*b + h*(h - 1)//2) - contacts(s, n, d, b)
            if h == 0:
                yield d, b, 0, 0, 0, charge
            for k in range(1, h):
                delta = natural(h - 2)//k + 1
                low = max((h*delta + 1)//2, k*delta,
                          min((3*h + 1)//2, h - 1 + natural(h - 2 - k)**2))
                if delta <= k and 2*low <= h*k:
                    assert k*delta <= k*(h - k)
                    yield d, b, k, delta, low, charge - 2*low


def colourable(s, n, target, triangle, weight, H):
    if n >= len(triangle):
        return
    t = triangle[n]
    bare = (5*n + (min(s, 13) - 5)*min(n, H))//2
    edges = n*s//2
    if 2*t <= bare + edges:
        # Keep forbidden edges and the smaller of the two marked colour classes.
        assert target is not None, (s, n, "colourable branch remains")
        assert target <= 100*t + (100 - 2*weight)*natural(t - bare), (s, n)


def check_dual(row, done, weights, high_limit, degree_limit=13):
    s, n, j = row["s"], row["n"], row["j"]
    if s == 8:  # Every noncolourable core has a vertex of marked degree ≥9.
        return 0, 0
    scale, base, y_cost = row["scale"], row["base"], row["Y"]
    high, core, contact = row["H"], row["core"], row["C"]
    assert row["core9"] == row["totalH"] == 0
    assert min(scale, high, core, contact) >= 0 and len(row["U"]) <= 1
    u, a = row["U"][0] if row["U"] else (weights[s-1], 0)
    assert u == weights[s-1] and a >= 0
    cases = skipped = 0
    for d, b, k, delta, _, charge in profiles(s, n):
        h = d - b
        if b > degree_limit or (h >= 9 and k <= 3):
            continue
        q = natural(n - 1 - d) + k
        f = price(done, s-1, q)
        if f is None:
            skipped += 1
            continue
        w = natural(k*(h-k) - k*delta)//2
        for y in range(h + 1):
            deletion = (n-2*d+2*y)*(100*d-u*h) - 2*f + 2*(100-u)*(w-k)
            rhs = (base - high*(b >= 6) + core*(h >= 8) + contact*charge
                   + y_cost*(k-y) + a*deletion)
            assert scale*(100*d-j*h) >= rhs, (s, n, d, b, k, y)
            cases += 1
    total = n*base - high_limit*high + 15*core
    if scale == 0:
        assert total > 0, (s, n, "no contradiction")
    else:
        assert row["floor"] is not None and total > 2*scale*(row["floor"]-1), (s, n)
    return cases, skipped


def price(done, s, n):
    """A missing small row costs zero. Only a proved exclusion skips a child."""
    first, stop = done[s]
    if n < first:
        return 0
    if n >= stop:
        assert done[s, stop] is None
        return None
    return done[s, n]


def top(done, n, s, K, u, c, g, e, balance, mark, lo, hi, sharp):
    """Check every local score, including all received counts, and sum by high count."""
    assert mark == 2*(s-2) or (sharp and (n, s, mark) == (67, 13, 16) and 4*c >= 2*g)
    best = [None, None]
    cases = 0
    for d, b, k, delta, low, charge in profiles(s, n):
        q = n - 1 - d + k
        f = price(done, s-1, q)
        if f is None:
            continue
        h = d - b
        if sharp:
            charge -= 2*natural(LINK.get((h, k), low)-low)
        w = natural(k*(h-k)-k*delta)//2
        ell = contacts(s, n, d, b)
        i = int(b >= 6)
        for t in range(b+1):
            if ell > 2*(4*(b-t)+(s-1)*t+(s-2)*h):
                continue
            W = t*(t-1+2*i)
            C = charge - 2*W
            D = 2*(t*(b-1)-W) + i*(mark*h-ell)
            E = t - i*b
            for y in range(h+1):
                r = (n-2*d+2*y)*(100*d-u*h) - 2*f + 2*(100-u)*(w-k)
                z = r + c*C + g*D + e*E + balance*(k-y)
                assert z <= (hi if i else lo), (n, K, d, b, k, t, y)
                if best[i] is None or z > best[i]:
                    best[i] = z
                cases += 1
    total = max((n-i)*lo+i*hi+4*i*(i-1)*(c+g) for i in range(K+1))
    assert best == [lo, hi] and total < 0
    print(f"n={n}, H<={K}: {cases} scores, maxima {best}, population bound {total}")
    done[s, n] = None


def verify_rows(rows, triangle, weights, done, high_limit, orders):
    cases = skipped = 0
    for s in sorted({row["s"] for row in rows}):
        stage = [row for row in rows if row["s"] == s]
        stop = orders[str(s)] + 1
        first = stage[0]["n"]
        closed = not (s == 12 and high_limit >= 15)
        assert [row["n"] for row in stage] == list(range(first, stop+int(closed)))
        done[s] = (first, stop)
        for row in stage:
            n, f = row["n"], row["floor"]
            assert (s, n) not in done and row["j"] == weights[s]
            assert n > s and (f is None) == (n == stop)
            assert f is None or (type(f) is int and f >= 0)
            assert all(type(value) is int for key, value in row.items() if key not in {"floor", "U"})
            assert all(type(v) is int for pair in row.get("U", []) for v in pair)
            colourable(s, n, f, triangle[s], weights[s], high_limit)
            tested, omitted = check_dual(row, done, weights, high_limit)
            cases += tested
            skipped += omitted
            done[s, n] = f
    print(f"{len(rows)} rows, {cases} scores, {skipped} profiles using predecessor exclusions")


def degree_ten_cuts(done, weights):
    for s, n, K, base, high, contact, balance in (
            (11, 53, 13, 10100, 40900, 433, 1732),
            (12, 60, 14, 11000, 46000, 430, 1880)):
        row = dict(s=s, n=n, j=31, floor=None, scale=0, base=base, H=high, core=0,
                   C=contact, Y=balance, U=[[weights[s-1], 1]], core9=0, totalH=0)
        cases, _ = check_dual(row, done, weights, K, degree_limit=10)
        print(f"Degree-ten exclusion n={n}, H<={K}: {cases} scores, total {n*base-K*high}")


def offer_stage(done, smaller, top):
    """Check both orientations on every bare pair and replay all feasible contacts."""
    assert top["j"] == 32 and 0 <= top["charge"] and 0 <= top["lowWeight"]
    assert all(type(v) is int for k, v in top.items() if k != "offers")
    offers = {}
    assert len(top["offers"]) == 14
    for b, row in enumerate(top["offers"]):
        assert len(row) == b+1
        for t, o in enumerate(row):
            assert all(type(x) is int for x in o.values())
            assert min(o["raw"], o["clipped"]) >= 0
            offers[b, t] = o

    def surplus(b, t, c, u):
        o = offers[b, t]
        paid = o["upperH"] if c >= 6 else o["upperL"] if b >= 6 else 0
        debt = 2*(o["raw"]*natural(c-1) + o["clipped"]*(c-u)) if b >= 6 else 0
        return paid - debt

    for b, t in offers:
        for c, u in offers:
            assert surplus(b, t, c, u) + surplus(c, u, b, t) >= 0, (b, t, c, u)
    print(f"{len(offers)**2} bare pair comparisons")

    best = [None, None]
    count = clamped = excluded = 0
    assert done[12] == smaller[12] == (53, 60) and smaller[12, 60] is None
    for d, b, k, delta, m, _ in profiles(13, 67):
        h = d-b
        q = 66-d+k
        if h >= k+3:
            m = max(m, min((3*h+1)//2, 2*h-5+(h-3-k)**2))
        w = natural(k*(h-k)-k*delta)//2
        ell = contacts(13, 67, d, b)
        i = int(b >= 6)
        # Use the secant formula directly, independently of the Lean case split.
        left, right = natural(2*b+h-13-delta), natural(2*b+h-13-k)
        excess = h*right if delta == k else 0
        if delta < k:
            assert h*delta <= 2*m <= h*k
            excess = ((h*k-2*m)*left + (2*m-h*delta)*right)//(k-delta)
        for t in range(b+1):
            if ell > 2*(4*(b-t)+12*t+11*h):
                continue
            if i+t:
                floor = price(smaller, 12, q)
                if floor is None:
                    excluded += 1
                    continue
            else:
                floor = price(done, 12, min(q, 59))
                clamped += int(q >= 60)
            o = offers[b, t]
            A = 2*((d-1)*b+natural(h*(h-1)//2-m)-t*(t-1+2*i))-ell
            B = 2*(b-t)*natural(b-10)+excess - (1-i)*natural(ell-2*(4*(b-t)+9*t)-12*h)
            for r in range(i*h+1):
                M = 16*h+6*r
                offer = t*o["upperH"] + i*((b-t)*o["upperL"] + o["raw"]*(M-ell)
                                          + o["clipped"]*(M-ell+4*natural(15-t-r)))
                for y in range(h+1):
                    deletion = (67-2*d+2*y)*(100*d-32*h) - 2*floor + 136*(w-k)
                    z = (deletion + top["balance"]*(k-y) + top["charge"]*(A+4*i*(15-r))
                         + offer + top["lowWeight"]*B)
                    assert z <= top["high" if i else "low"], (d, b, k, t, r, y, z)
                    best[i] = z if best[i] is None else max(best[i], z)
                    count += 1
    total = max((67-i)*best[0]+i*best[1] for i in range(17))
    assert best == [top["low"], top["high"]] and total == top["population"] == -1696
    print(f"n=67, H<=16: {count} scores, maxima {best}, population bound {total}")
    print(f"{clamped} profiles restricted to order 59, {excluded} using the fifteen-high ceiling")


def verify(path, triangle, smaller=None):
    data = path.read_bytes()
    print(path.name, sha256(data).hexdigest())
    obj = json.loads(data)
    high = 14 if "rows31" in obj else 16 if "top" in obj else 15
    assert obj["weights"] == WEIGHTS[high]
    assert obj["orders"] == {"8": 34, "9": 40, "10": 47, "11": 54, "12": 60 if high == 14 else 59}
    weights = dict(enumerate(obj["weights"], 8))
    done = {}
    assert len(obj["rows"]) == (93 if high == 14 else 91)
    verify_rows(obj["rows"], triangle, weights, done, high, obj["orders"])
    if high == 14:
        degree_ten_cuts(done, weights)
        top(done, 67, 13, 14, 37, 460, 370, 360, 2000, 22, -9066, -9379, False)
        prior = {key: v for key, v in done.items() if (key[0] if isinstance(key, tuple) else key) < 12}
        assert [row["n"] for row in obj["rows31"]] == list(range(53, 62))
        assert all(row["s"] == 12 for row in obj["rows31"])
        verify_rows(obj["rows31"], triangle, {**weights, 12: 31}, prior, high, obj["orders"])
        floors = [prior[12, n] for n in range(55, 61)]
        assert all(x >= y for x, y in zip(floors, LEGACY))
        print("P31 at 55..60", floors, "surpluses", [x-y for x, y in zip(floors, LEGACY)])
        top(prior, 67, 13, 13, 31, 444, 318, 503, 2104, 22, -8125, -6763, False)
    elif high == 15:
        top(done, 60, 12, 15, 39, 409, 325, 3268, 1854, 20, -3594, -31966, True)
        print("P32 at 53..59", [done[12, n] for n in range(53, 60)])
        top(done, 67, 13, 15, 32, 548, 325, 3668, 2046, 16, -6060, -28394, True)
        return done
    else:
        if smaller is None:
            smaller = verify(ROOT / "Order67G11FifteenCertificate.json", triangle)
        print("H<=16 P32 at 53..59", [done[12, n] for n in range(53, 60)])
        offer_stage(done, smaller, obj["top"])


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificates", type=Path, nargs="*")
    args = parser.parse_args()
    triangle = triangle_rows()
    assert len(triangle[3]) == 9
    smaller = None
    for path in args.certificates or [ROOT / "Order67G11Certificate.json",
                                      ROOT / "Order67G11FifteenCertificate.json",
                                      ROOT / "Order67G11SixteenCertificate.json"]:
        smaller = verify(path, triangle, smaller) or smaller


if __name__ == "__main__":
    main()
