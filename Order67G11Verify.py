"""Replay the G11 fixed-weight integer bounds and order-67 clipped contact scan.

Run python Order67G11Verify.py [certificate.json]. This standard-library check
tests finite inequalities and all predecessor indices, not graph semantics.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
WEIGHT = {8: 50, 9: 45, 10: 42, 11: 38, 12: 31}
EXCLUDED = {8: 35, 9: 41, 10: 48, 11: 54}
WIDE = [19318, 20538, 21702, 22889, 24108, 25354, 26748, 28391]


def triangle_rows():
    """Check each Lean elementary witness, including the first impossible order."""
    src = (ROOT / "Order67Generalisation11TriangleData.lean").read_text("utf-8-sig")
    out = {0: [0]}
    for s in range(1, 13):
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
    budget = max(2*(s + (2 + (j > 1) if s == 13 else 4))*(s + 1 - d - j) + 2*b*j + (d-b)*caps[j]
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


def colourable(s, n, target, triangle):
    if n >= len(triangle):
        return
    t = triangle[n]
    bare = (5*n + (min(s, 13) - 5)*min(n, 13))//2
    edges = n*s//2
    if 2*t <= bare + edges:
        # Keep forbidden edges and the smaller of the two marked colour classes.
        assert target is not None, (s, n, "colourable branch remains")
        assert target <= 100*t + (100 - 2*WEIGHT[s])*natural(t - bare), (s, n)


def noncolourable(row, done, sharp):
    s, n, j = row["s"], row["n"], row["j"]
    # A noncolourable core has some marked degree at least nine.
    if s == 8:
        return 0, 0
    scale, base, Y = row["scale"], row["base"], row["Y"]
    H, core, C = row["H"], row["core"], row["C"]
    assert row["core9"] == row["totalH"] == 0
    assert min(scale, H, core, C) >= 0 and len(row["U"]) <= 1
    u, a = row["U"][0] if row["U"] else (WEIGHT[s-1], 0)
    assert u == WEIGHT[s-1] and a >= 0
    cases = skipped = 0
    for d, b, k, delta, _, charge in profiles(s, n):
        h = d - b
        q = natural(n - 1 - d) + k
        if q >= EXCLUDED[s-1]:
            assert done[s-1, EXCLUDED[s-1]] is None
            skipped += 1
            continue
        # A zero deletion coefficient does not consume a predecessor.
        f = done[s-1, q] if a else 0
        assert f is not None
        t = h-k
        w = natural(k*t - k*delta)//2
        if sharp:
            w = min(w, t*natural(t - 1)//4)
        for y in range(h + 1):
            deletion = (n - 2*d + 2*y)*(100*d - u*h) - 2*f + 2*(100-u)*(w-k)
            rhs = base - H*(b >= 6) + core*(h >= 8) + C*charge + Y*(k-y) + a*deletion
            assert scale*(100*d - j*h) >= rhs, (s, n, d, b, k, y)
            cases += 1
    total = n*base - 13*H + 15*core
    if scale == 0:
        assert total > 0, (s, n, "no contradiction")
    else:
        assert row["floor"] is not None and total > 2*scale*(row["floor"] - 1), (s, n)
    return cases, skipped


def wide_scan(done):
    floors = [done[12, n] for n in range(53, 61)]
    assert all(f >= target for f, target in zip(floors, WIDE))
    best = [None, None]
    cases = 0
    for d, b, k, delta, low, charge in profiles(13, 67):
        h = d - b
        q = 66 - d + k
        assert 53 <= q <= 66
        w = natural(k*(h-k) - k*delta)//2
        ell = contacts(13, 67, d, b)
        i = int(b >= 6)
        for t in range(b + 1):
            if b-t > 7:
                assert ell > 2*(4*(b-t) + 12*t + 11*h)
                continue
            W = t*(t-1+2*i)
            C = charge - 2*W
            D = 2*(t*(b-1)-W) + i*(22*h-ell)
            E = t - i*b
            for y in range(h + 1):
                r = ((67 - 2*d + 2*y)*(100*d - 31*h)
                     - 2*WIDE[min(q, 60)-53] + 138*(w-k))
                z = r + 444*C + 318*D + 503*E + 2104*(k-y)
                if best[i] is None or z > best[i]:
                    best[i] = z
                cases += 1
    total = max((67-i)*best[0] + i*best[1] + 4*i*(i-1)*(444+318) for i in range(14))
    assert best == [-7475, -6693] and total == -15171
    print("Cap-12 floors at 53..60", floors)
    print("Clipped scan local scores", cases, "maxima", best, "population bound", total)


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path, nargs="?", default=ROOT / "Order67G11Certificate.json")
    parser.add_argument("--sharp", action="store_true",
                        help="Also use the stronger 4w <= t(t-1) bound.")
    args = parser.parse_args()
    data = args.certificate.read_bytes()
    print(args.certificate.name, sha256(data).hexdigest())
    obj = json.loads(data)
    assert obj["weights"] == list(WEIGHT.values())
    assert obj["orders"] == {"8": 34, "9": 40, "10": 47, "11": 53, "12": 60}
    tri = triangle_rows()
    done = {}
    cases = skipped = 0
    for row in obj["rows"]:
        s, n, f = row["s"], row["n"], row["floor"]
        assert (s, n) not in done and s in WEIGHT and row["j"] == WEIGHT[s]
        assert n > s and (f is None) == (EXCLUDED.get(s) == n)
        assert f is None or (type(f) is int and f >= 0)
        assert all(type(value) is int for k, value in row.items() if k not in {"floor", "U"})
        assert all(type(v) is int for pair in row.get("U", []) for v in pair)
        colourable(s, n, f, tri[s])
        tested, omitted = noncolourable(row, done, args.sharp)
        cases += tested
        skipped += omitted
        done[s, n] = f
    for s, n in EXCLUDED.items():
        assert done[s, n] is None
    print("Verified rows", len(done), "integer local scores", cases,
          "profiles using proved predecessor exclusions", skipped)
    wide_scan(done)


if __name__ == "__main__":
    main()
