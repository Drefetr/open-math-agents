"""Independent, solver-free replay of the order-178 denominator certificates."""
import re

from check_profiles import ROOT, Z, attach, joint_check, read, terms

ROLES = ("stay", "pre", "last", "idle")
SOURCE = ROOT / "lean"
HOST = re.compile(r"⟨\.(stay|pre|last|idle),⟨(\d+),(\d+),(\d+),(\d+),(true|false)⟩,(\d+),(\d+),0⟩")
RHS = [58, 35, 1, 84, 0, 0, -58, -35, -1, -84, 0, 0,
       888, 0, 0, 0, 19, 296, 247, 0] + [296, 296, 247, 247]*33


def column(label):
    """One coefficient per lower bound in HostSystem178.system."""
    role, m, b, a, q, e, B = label
    live, pre, gone = role != "idle", role == "pre", role in ("pre", "last")
    row = (int(live), m, b, a, q)
    w, _, _, f, g, h, u, v, _ = terms(21, 178, 0 if live else 94, row)
    fixed = [int(role == r) for r in ROLES] + [u, v]
    exterior = b-a
    x = q-8 if live else 0
    paid = w - (16+2*e+4*B if gone else 0)
    inactive = -(2*exterior+m-q) if gone else 0 if live else w
    score = 122*paid-8*inactive
    if not gone:
        step = 122 if live else 114
        # Enumerate every ordered pair directly, including unequal idle pairs.
        residual = [-Z(21, 142, d)-step*d for d in range(22)]
        best = max(l+r for i, l in enumerate(residual)
                   for j, r in enumerate(residual) if i+j <= w)
        bound = min(-3668, 14*w-4024, 24*w-4212) if live else min(-3420, 20*w-3980)
        assert best == bound
        score += best
    values = fixed + [-c for c in fixed] + [
        f, g, h, (2*B-b-exterior)*gone, int(role == "stay" and exterior <= 3),
        x, x-2*e*pre, score]
    for r in range(-19, 14):
        if pre and 3*e+2*B-26 >= r:
            c, t, loss = 8, 8+a, 0
        else:
            c = min(x, max(0, (r-1+2*(13-exterior))//3))
            t = x-min(x, max(0, (3*x+2*b-26-r+3)//3))
            loss = 2*e*pre
        values.extend((c, t, c-loss, t-loss))
    assert len(values) == len(RHS)
    return values


def parse_label(text):
    role, m, b, a, q, flag, e, B = HOST.fullmatch(text).groups()
    assert (flag == "true") == (role != "idle")
    return (role, *map(int, (m, b, a, q, e, B)))


def refutation(labels):
    # Parse only the closed proof tree. Every node has two children or none.
    src = (SOURCE / "Denominators178.lean").read_text()
    tree = src.split("private def tree178 : ProofTree :=")[1].split("theorem refutation178")[0]
    system = list(zip(*[column(x) for x in labels], RHS, strict=True))
    pos = 0
    lower = []

    def consume(pattern):
        nonlocal pos
        match = re.match(r"\s*" + pattern, tree[pos:])
        assert match is not None, tree[pos:pos+80]
        pos += match.end()
        return match.groups()

    def check(rows):
        kind, data = consume(r"\(\.(split|leaf)\s*\[([^\]]+)\]")
        if kind == "split":
            indices = [parse_label(part) for part in data.split(", ")]
            assert set(indices) <= set(labels)
            n = int(consume(r"(\d+)")[0])
            count = [int(x in indices) for x in labels]
            check([(*count, n+1)] + rows)
            check([(*(-v for v in count), -n)] + rows)
        else:
            assert re.fullmatch(r"\s*\(\d+,\d+\)(?:,\s*\(\d+,\d+\))*", data)
            weights = [(int(i), int(k)) for i, k in re.findall(r"\((\d+),(\d+)\)", data)]
            sums = [sum(k*rows[i][j] for i, k in weights) for j in range(len(labels)+1)]
            assert max(sums[:-1]) <= 0 < sums[-1]
            lower.append(sums[-1])
        consume(r"\)")

    check(system)
    assert not tree[pos:].strip()
    assert len(lower) == 26 and min(lower) == 23
    print(f"178 denominator 1 excluded on {len(labels)} host types, {len(lower)} leaves, "
          f"smallest positive right side {min(lower)}.")


def witness(labels, name, den, expected):
    path = SOURCE / f"{name}.lean"
    rows = list(read(path, f"{name}Hosts"))
    new = {(g, *x[:6]) for _, g, x in rows} - set(labels)
    if den == 2:
        assert not new
        assert sum(c for c, g, x in rows if (g, *x[:6]) == ("pre", 8, 13, 2, 8, 0, 11)) == 1
    else:
        assert den == 1 and len(new) == 11
    data = path.read_text().split(f"def {name}Tags : List Tag := [\n")[1].split("]")[0]
    tags = [tuple(map(int, re.fullmatch(r"  ⟨(\d+),(\d+),(\d+),(\d+)⟩", line).groups()))
            for line in data.split(",\n")]
    sides = joint_check(21, 178, attach(rows, tags), den)
    assert sides == expected
    assert max(3*(x[3]-8)+2*x[1]-26 for _, g, x in rows if g != "idle") == 7
    print(f"178 denominator {den} verified, {len(new)} new host labels, "
          f"scaled side degrees {sides[0]}, comparisons {sides[1]}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    archive = read(SOURCE / "Paired21.lean", "pairs178")
    labels = list(dict.fromkeys((g, *x[:6]) for _, g, x in archive if g in ROLES))
    assert len(labels) == 33
    refutation(labels)
    witness(labels, "Half178", 2, ([4288, 4294], [4, 184]))
    witness(labels, "Unit178", 1, ([2144, 2146], [0, 6]))
