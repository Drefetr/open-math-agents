"""Replay the seven-neighbour cut on the four profiles passing the marked-edge test."""
from check_profiles import ROOT, attach, edge_totals, joint_check, read, read_tags, tag_list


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
