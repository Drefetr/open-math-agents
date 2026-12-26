"""Exact checks of the recorded samples, independent of the search solvers."""
from collections import Counter
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "Cap19Research/AdaptiveClosure"))
from cert import terms, types, Z


def read(source, name):
    text = source.read_text().split(f"def {name} : Profile := [\n")[1].split("]")[0]
    pattern = r"  \((\d+),⟨(stay|pre|last|idle|d0|d1),⟨(\d+),(\d+),(\d+),(\d+),(true|false)⟩,(\d+),(\d+),(\d+)⟩\)"
    for line in text.split(",\n"):
        weight, role, z, b, a, w, flag, e, B, d = re.fullmatch(pattern, line).groups()
        assert (flag == "true") == (role in ("stay", "pre", "last"))
        yield int(weight), role, tuple(map(int, (z, b, a, w, e, B, d)))


def expand(rows):
    for count, role, data in rows:
        assert role != "d0"
        yield count * (2 if role == "d1" else 1), role, data
        if role == "idle":
            z, b, a, w, _, _, d = data
            assert 2*(b-a) + z-w <= 2*d <= 2*b+z
            yield 2*count, "d0", (0, 0, 0, 0, 0, 0, d)


def check(cap, n, rows, den, integral=False):
    s, k, m = (70, 26, -18) if cap == 20 else (94, 35, -20)
    width = cap-8
    base = 16+8*k
    discount = width*((s-20-k)//11)+(cap-16)*((s-20-k)//19)
    valid = set(types(cap))
    targets = dict(stay=s-k-1, pre=k, last=1, idle=n-s, d0=2*(n-s), d1=2*(s-k-1))
    counts = Counter()
    signed = Counter()
    parity = Counter()
    sums = Counter()
    cuts = {r: [0]*4 for r in range(m+1, width+1)}
    first, initial = [], []
    violation = 0
    for count, role, (z, b, a, w, e, B, d) in rows:
        assert count > 0 and 0 <= d <= cap
        counts[role] += count
        if role in ("d0", "d1"):
            sums["Z"] -= count*Z(cap, n-1-k, d)
            sums["paid"] -= count*d
            if role == "d0":
                signed["inactive"] -= count*d
                violation -= count*max(0, 16-d)
            if integral:
                assert count % 2 == 0
                parity["side"] += count//2*d
            continue
        live = role != "idle"
        row = (int(live), z, b, a, w)
        assert row in valid
        weight, _, _, f, g, h, u, v, _ = terms(cap, n, s if not live else 0, row)
        signed["bare"] += count*u
        signed["mark"] += count*v
        parity["bare"] += count*b
        parity["mark"] += count*z
        sums["paid"] += count*weight
        sums["F"] += count*f
        sums["G"] += count*g
        sums["H"] += count*h
        if not live:
            signed["inactive"] += count*weight
            parity["idle-b"] += count*(b-a)
            parity["idle-m"] += count*(z-w)
            violation += count*max(0, 32-weight)
            continue
        parity["live-b"] += count*a
        parity["live-m"] += count*w
        x = w-8
        initial.append(3*x+2*b-2*width)
        score = 3*e+2*B-2*width
        if role == "stay":
            sums["reserve"] += count*(2*(b-a) <= m+2*width)
        else:
            assert 0 <= e <= x and b-a <= B <= b
            assert (score >= m if role == "pre" else score <= m)
            if role == "pre" and (e, B) == (x, b):
                first.append(score)
            sums["crossing"] += count*(2*B-b-(b-a))
            signed["inactive"] -= count*(2*(b-a)+z-w)
            sums["paid"] -= count*(16+2*e+4*B)
        sums["root"] += count*x
        sums["energy"] += count*(x-(2*e if role == "pre" else 0))
        for r, vec in cuts.items():
            if role == "pre" and score >= r:
                c, t, loss = 8, 8+a, 0
            else:
                c = max(0, min(x, (r-1+2*(width-b+a))//3))
                t = x-min(x, max(0, (initial[-1]-r+3)//3))
                loss = 2*e if role == "pre" else 0
            for j, value in enumerate((c, t, c-loss, t-loss)):
                vec[j] += count*value
    assert all(counts[r] == den*target for r, target in targets.items())
    assert all(v == 0 for v in signed.values())
    for name, target in dict(Z=0, paid=0, crossing=0, F=3*base, G=0, H=0, root=base,
                             energy=base-discount, reserve=19).items():
        assert sums[name] >= den*target, (n, name)
    for c, t, cs, ts in cuts.values():
        assert min(c, t) >= den*base and min(cs, ts) >= den*(base-discount)
    if integral:
        assert den == 1 and all(v % 2 == 0 for v in parity.values())
        assert max(initial) in first
    return parity["bare"], violation


def audit():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for cap, deficits in [(20, {160: 26, 161: 44642}),
                          (21, dict(zip(range(173, 179), (29693, 25519, 16211, 22880, 23788, 1642673))))]:
        source = ROOT.parent / f"Cap{cap}Research/lean/Profiles{cap}.lean"
        for n, deficit in deficits.items():
            original = list(read(source, f"profile{n}"))
            den = 1 if n == 160 else 65536 if n == 178 else 1024
            bare, value = check(cap, n, original, den)
            assert value == deficit
            if cap == 20:
                assert bare == {160: 2177, 161: 2249484}[n]
                new = list(read(ROOT / "lean/Refinement20.lean", f"integral{n}"))
                assert {(r, x) for _, r, x in new} <= {(r, x) for _, r, x in original}
                assert check(cap, n, new, 1, True) == {160: (2190, 36), 161: (2176, 48)}[n]
            if n in PAIRED:
                paired = list(read(ROOT / f"lean/Paired{cap}.lean", f"pairs{n}"))
                _, delta = check(cap, n, expand(paired), 4 if n == 178 else 1, n != 178)
                assert delta <= 0
    print(f"Rechecked eight original profiles, two integer reweightings and {len(PAIRED)} paired profiles.")


PAIRED = {160, 161, 173, 174, 175, 176, 177, 178}

if __name__ == "__main__":
    audit()
