"""Exact checks of the recorded samples, independent of the search solvers."""
from collections import Counter
from fractions import Fraction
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


def check(cap, n, rows, den, integral=False, *, linked=False):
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
            if integral and not linked:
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
        assert den == 1
    if integral or linked:
        assert all(v % 2 == 0 for v in parity.values())
        assert max(initial) in first
    return parity["bare"], violation


def joint_check(cap, n, rows, den=1):
    """Expand linked labels only after checking the two degrees on each host."""
    k = 26 if cap == 20 else 35
    flat = []
    degree = [0, 0]
    comparison = [0, 0]
    for count, role, (z, b, a, w, e, B, left, right) in rows:
        assert role in ("stay", "pre", "last", "idle")
        flat.append((count, role, (z, b, a, w, e, B, 0)))
        if role in ("pre", "last"):
            assert left == right == 0
            continue
        assert 2*(b-a) + z-w <= left+right <= z+2*b
        for i, d in enumerate((left, right)):
            assert 0 <= d <= cap
            degree[i] += count*d
            comparison[i] -= count*Z(cap, n-1-k, d)
            flat.append((count, "d1" if role == "stay" else "d0", (0, 0, 0, 0, 0, 0, d)))
    assert min(comparison) >= 0
    assert all(x % 2 == 0 for x in degree)
    check(cap, n, flat, den, den == 1, linked=True)
    return degree, comparison


def attach(rows, tags):
    """Use the archived idle pairs and substitute only the tagged degrees."""
    stay = [(c, x) for c, role, x in rows if role == "stay"]
    remaining = [c for c, _ in stay]
    result = []
    for count, i, left, right in tags:
        assert 0 <= i < len(stay) and 0 < count <= remaining[i]
        remaining[i] -= count
        result.append((count, "stay", (*stay[i][1][:6], left, right)))
    assert not any(remaining)
    for count, role, x in rows:
        if role in ("pre", "last", "idle"):
            result.append((count, role, (*x, x[-1])))
    return result


def tag_list(path, name):
    raw = path.read_text().split(f"def {name} : List Tag := [\n")[1].split("]")[0]
    return [tuple(map(int, re.fullmatch(r"  ⟨(\d+),(\d+),(\d+),(\d+)⟩", line).groups()))
            for line in raw.split(",\n")]


def read_tags(n):
    module = "Reweighted" if n in BOUNDS else "JointProfiles"
    return tag_list(ROOT / f"lean/{module}.lean", f"tags{n}")


# Earlier joint witnesses only. The new full-domain tests use the same
# order and denominator with different host lists.
# X, terminal marked mass, marked crossing, required and available edges.
# All counts are multiplied by the denominator in the second key position.
EDGE_COUNTS = {
    (160, 1): (17, 358, 171, 251, 247),
    (161, 1): (2, 370, 154, 248, 238),
    (173, 1): (4, 498, 286, 342, 340),
    (174, 1): (13, 400, 311, 344, 379),
    (175, 1): (11, 450, 239, 332, 344),
    (176, 1): (24, 482, 229, 329, 324),
    (177, 1): (15, 500, 202, 327, 313),
    (178, 3): (9, 1456, 554, 997, 949),
    (178, 2): (4, 966, 381, 667, 637),
    (178, 1): (0, 478, 208, 330, 322),
}


def edge_totals(rows):
    """Recover the two crossings and check the independent payment identity."""
    required = q_sum = crossing = marked = bare = degrees = 0
    paid = exterior = 0
    for c, role, (m, b, a, q, e, B, left, right) in rows:
        paid += c*(m+2*b-left-right)
        if role in ("pre", "last"):
            paid -= c*(16+2*e+4*B)
            exterior += c*(m-q)
            required += c*(8+e)
            q_sum += c*q
            # Initially a internal bare neighbours, with b-B already deleted.
            crossing += c*(a-2*(b-B))
        elif role == "stay":
            marked += c*m
            bare += c*b
            degrees += c*(left+right)
    terminal = degrees-2*(bare-crossing)
    lost = marked-terminal
    available = Fraction(q_sum+lost, 2)
    assert paid-2*exterior == 2*(available-required)
    return (crossing, terminal, lost, required, available), paid, exterior


def audit_edges(n, den, rows):
    """Check the original ten assignments against the marked-edge cut."""
    counts, paid, exterior = edge_totals(rows)
    assert counts == EDGE_COUNTS[n, den]
    crossing, terminal, lost, required, available = counts
    assert (required <= available) == (n in (174, 175))
    print(f"{n} denominator {den}, scaled bare crossing {crossing}, terminal marked {terminal}, "
          f"marked crossing {lost}, required {required}, available {available}, "
          f"slack {available-required}, paid {paid}, required paid {2*exterior}.")


def active_sums(rows, r):
    lhs = sum(c*max(0, 2*r-z-2*b) for c, g, (z, b, *_) in rows if g == "stay")
    rhs = sum(2*c*max(0, r-x[-1]) for c, g, x in rows if g == "d1")
    return lhs, rhs


def fixed_upper(cap, n, rows):
    """Check every allowed pair directly, using the original host budgets."""
    k = 26 if cap == 20 else 35
    score = [-Z(cap, n-1-k, d) for d in range(cap+1)]
    paid = idle = 0
    pools = {"stay": Counter(), "idle": Counter()}
    for c, role, (z, b, a, w, e, B, _) in rows:
        if role == "d1":
            continue
        paid += c*(z+2*b)
        if role in pools:
            pools[role][z+2*b] += c
            if role == "idle":
                idle += c*(z+2*b)
        else:
            paid -= c*(16+2*e+4*B)
            idle -= c*(2*(b-a)+z-w)

    def upper(group, limit, t):
        step = score[t]-score[t-1]
        assert step >= 0
        total = step*limit
        for width, count in pools[group].items():
            total += count*max(score[l]+score[r]-step*(l+r)
                               for l in range(cap+1) for r in range(cap+1) if l+r <= width)
        return total

    t, target = BOUNDS[n]
    value = upper("idle", idle, 17) + upper("stay", paid-idle, t)
    assert value == target < 0
    return value


def audit_active(cap, n, rows, den):
    r, lhs, rhs = PAIRED[n]
    assert active_sums(rows, r) == (lhs, rhs) and lhs > rhs
    assert max(a-b for a, b in (active_sums(rows, i) for i in range(cap+1))) == lhs-rhs
    print(f"{n} r={r} active deficit {Fraction(lhs-rhs, den)}", end=", ")
    if n in BOUNDS:
        limit = Fraction(fixed_upper(cap, n, rows), den)
        print(f"fixed-host comparison <= {limit}", end=", ")
        new = list(read(ROOT / "lean/Reweighted.lean", f"hosts{n}"))
        assert {(g, x[:6]) for _, g, x in new} <= {
            (g, x[:6]) for _, g, x in rows if g in ("stay", "pre", "last", "idle")}
        rows = new
        den = 3 if n == 178 else 1
    linked = attach(rows, read_tags(n))
    degree, comparison = joint_check(cap, n, linked, den)
    print(f"joint denominator {den}, degree sums {degree}, comparisons {comparison}")
    audit_edges(n, den, linked)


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
            paired = list(read(ROOT / f"lean/Paired{cap}.lean", f"pairs{n}"))
            den = 4 if n == 178 else 1
            _, delta = check(cap, n, expand(paired), den, n != 178)
            assert delta <= 0
            audit_active(cap, n, paired, den)
    print("Rechecked eight original profiles, two integer reweightings, eight inactive pairings "
          "and eight joint profiles.")


# Threshold and both numerators, in the original units of each archive.
PAIRED = {
    160: (11, 23, 0), 161: (12, 42, 0), 173: (11, 24, 0), 174: (12, 57, 42),
    175: (13, 73, 0), 176: (12, 54, 0), 177: (13, 90, 52), 178: (13, 359, 0),
}
BOUNDS = {161: (13, -120), 176: (14, -128), 178: (15, -2996)}

if __name__ == "__main__":
    audit()
