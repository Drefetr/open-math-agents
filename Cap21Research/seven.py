"""Replay the seven-neighbour cut on four assignments and the entire order-178 domain."""
import re

from check_profiles import ROOT, Z, attach, edge_totals, joint_check, read, read_tags, tag_list, terms, types


def audit(name, n, den, rows, expected):
    joint_check(21, n, rows, den)
    (crossing, _, _, required, available), paid, exterior = edge_totals(rows)
    slack = available - required
    assert 2*slack == paid - 2*exterior >= 0
    outside = full = rounded = 0
    for count, role, (m, b, a, q, _, _, left, right) in rows:
        if role != "stay":
            continue
        # How many bare neighbours would need to be deleted to retain
        # seven marked neighbours inside the support?
        def gap(deleted):
            return max(0, 7 + (m-q) + 2*(b-deleted) - (left+right))

        outside += count*gap(a)
        full += count*gap(0)
        rounded += count*next(i for i in range(gap(0)+1) if gap(i) == 0)
    assert (2*slack, crossing, outside, full, rounded) == expected
    assert outside > slack and full > slack + 2*crossing and rounded > slack + crossing
    if n == 178:
        assert paid == exterior == 0
        _, role, (m, b, a, q, _, _, left, right) = rows[0]
        assert role == "stay" and 7 + (m-q) + 2*(b-a) == 31 > left + right == 28
    print(f"{name} denominator {den}, numerator slack {slack}, bare crossing {crossing}, "
          f"outside deficit {outside}, full deficit {full}, rounded sum {rounded}.")


def weights():
    """Read the original seven-neighbour prices directly from Lean."""
    linear = (ROOT / "lean/SevenLinear178.lean").read_text()
    raw = linear.split("def thresholds : List Slice := [")[1].split("]")[0]
    cuts = [tuple(map(int, re.fullmatch(r"⟨(-?\d+),(\d+),(\d+),(\d+),(\d+)⟩", x).groups()))
            for x in re.split(r",\s+(?=⟨)", raw.strip())]
    assert all(-19 <= r <= 13 for r, *_ in cuts)
    raw = linear.split("def weights : Bid :=")[1].split("def correction")[0]
    return cuts, tuple(map(int, re.findall(r"-?\d+", raw)))


def full_domain():
    """Check the universal order-178 contradiction with Python integers."""
    cuts, prices = weights()
    u, v, off, z, paid, f, g, h, root, energy, reserve, crossing = prices
    assert min(z, paid-1800, f, g, h, root, energy, reserve, crossing-7200) >= 0
    lower = 888*f + 296*root + 247*energy + 19*reserve
    lower += sum(296*(c+t) + 247*(cs+ts) for _, c, t, cs, ts in cuts)

    # Enumerate all ordered pairs, even those excluded by the width bounds.
    active = [-z*Z(21, 142, d) - paid*d for d in range(22)]
    inactive = [score-off*d for d, score in enumerate(active)]
    assert max(inactive) == -171000
    maxima = [None]*4
    counts = [0]*4

    def record(role, value):
        counts[role] += 1
        if maxima[role] is None or value > maxima[role]:
            maxima[role] = value

    for row in types(21):
        live, m, b, a, q = row
        w, _, x, F, G, H, bare, mark, _ = terms(21, 178, 0 if live else 94, row)
        base = u*bare + v*mark + paid*w + f*F + g*G + h*H + (root+energy)*x
        if not live:
            record(3, base + off*w)
            continue
        exterior = b-a
        floor = 7 + m-q + 2*b
        correction = min(-434000, -354800 - 3600*floor)
        assert all(l+r - 3600*max(0, floor-i-j) <= correction
                   for i, l in enumerate(active) for j, r in enumerate(active))
        late = []
        for r, c, t, cs, ts in cuts:
            C = min(x, max(0, (r-1 + 2*(13-exterior))//3))
            T = min(x, max(0, (r-1 + 2*(13-b))//3))
            late.append((r, (c+cs)*C + (t+ts)*T, cs+ts, (c+cs)*8 + (t+ts)*(8+a)))
        record(0, base + correction + reserve*(exterior <= 3) + sum(item[1] for item in late))
        for e in range(x+1):
            for B in range(exterior, b+1):
                height = 3*e + 2*B - 26
                selected = (base - off*(2*exterior + m-q) - paid*(16 + 2*e + 4*B)
                            + crossing*(2*B-b-exterior))
                if height >= -20:
                    bonus = sum(early if r <= height else cost - 2*e*loss
                                for r, cost, loss, early in late)
                    record(1, selected - 2*energy*e + bonus)
                if height <= -20:
                    record(2, selected + sum(item[1] for item in late))

    assert counts == [2380, 23387, 5253, 12188]
    assert maxima == [269554, 277817, 431181, 330934]
    upper = sum(n*value for n, value in zip([58, 35, 1, 84], maxima)) + 168*max(inactive)
    assert (lower, upper, lower-upper) == (24965709, 24859364, 106345)
    assert lower-upper > 59*1800
    print(f"178 full domain, stay/pre/last/idle counts {counts}, maxima {maxima}, "
          f"{counts[0]*22**2} ordered pairs, lower {lower}, upper {upper}, gap {lower-upper} per denominator.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    for name, den, expected in [("EdgeUnit178", 1, (0, 0, 37, 181, 100)),
                                ("EdgeHalf178", 2, (0, 4, 70, 366, 218))]:
        path = ROOT / "lean" / f"{name}.lean"
        rows = attach(list(read(path, name + "Hosts")), tag_list(path, name + "Tags"))
        audit(name, 178, den, rows, expected)
    for n, expected in [(174, (70, 13, 144, 237, 126)), (175, (24, 11, 60, 222, 123))]:
        name = f"pairs{n}"
        rows = attach(list(read(ROOT / "lean/Paired21.lean", name)), read_tags(n))
        audit(name, n, 1, rows, expected)
    full_domain()
