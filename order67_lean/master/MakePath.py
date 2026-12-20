"""Reproduce the seven-position head certificates with Python 3.10+.

By default this checks both generated Lean files against a fresh run.
Pass --write to regenerate them. The Lean kernel checks every certificate
without running this script.
"""

from argparse import ArgumentParser
from itertools import combinations, product
from pathlib import Path


SLOTS = range(7)
PAIRS = tuple(combinations(SLOTS, 2))
WIDTH = 1 << 15
UNIVERSE = (1 << WIDTH) - 1


def planes(root):
    """Bit w of an entry tests adjacency in completion w of the root row."""
    a = [[0] * 7 for _ in SLOTS]
    for i in range(1, 7):
        if root & (1 << (i - 1)):
            a[0][i] = a[i][0] = UNIVERSE
    for k, (i, j) in enumerate(combinations(range(1, 7), 2)):
        width = 1 << k
        a[i][j] = a[j][i] = (UNIVERSE // ((1 << width) + 1)) << width
    return a


def recipes(a, pair, target):
    """Enumerate by number of assigned heads. Omit redundant mutual arcs."""
    start = (0 if target else 2) if pair else 1
    for count in SLOTS:
        for sources in combinations(range(start, 7), count):
            options = [[j for j in SLOTS if a[i][j]] for i in sources]
            for dest in product(*options):
                p = list(SLOTS)
                if not pair:
                    p[0] = target
                for i, j in zip(sources, dest):
                    p[i] = j
                if any(i > j and p[j] == i for i, j in zip(sources, dest)):
                    continue
                if pair and target and ((p[0] == 2 or p[2] == 0) != (p[1] == 2 or p[2] == 1)):
                    continue
                yield p
        yield None


def cover(root, pair, target):
    """Greedily cover the remaining graph words after each recipe size."""
    a = planes(root)

    def clique(vertices):
        bits = UNIVERSE
        for i, j in combinations(vertices, 2):
            bits &= a[i][j]
        return bits

    domain = a[1][2] if pair and target else UNIVERSE
    for quad in combinations(SLOTS, 4):
        domain &= ~clique(quad)

    triangles = [(i, j, k, clique((i, j, k))) for i, j, k in combinations(SLOTS, 3)]
    triangles = [t for t in triangles if t[3] & domain]
    conflict = {}
    for i, j in PAIRS:
        for u, v in product(SLOTS, repeat=2):
            if len({i, j, u, v}) == 4:
                conflict[i, j, u, v] = a[i][j] & a[i][u] & a[j][v] & ~(a[i][v] | a[j][u])

    def rejected(p):
        bits = 0
        for i, j, k, tri in triangles:
            ij = p[i] == j or p[j] == i
            jk = p[j] == k or p[k] == j
            ik = p[i] == k or p[k] == i
            if ij == jk == ik:
                bits |= tri
        for i, j in PAIRS:
            bits |= conflict.get((i, j, p[i], p[j]), 0)
        return bits

    remaining = domain
    candidates = {}
    output = []
    for p in recipes(a, pair, target):
        if p is not None:
            valid = remaining & ~rejected(p)
            if valid:
                candidates[valid] = p
            continue
        while candidates:
            best = max(candidates, key=lambda x: (x & remaining).bit_count())
            if not best & remaining:
                break
            p = candidates.pop(best)
            output.append(sum(j << (3 * i) for i, j in enumerate(p)))
            remaining &= ~best
        candidates.clear()
        if not remaining:
            return output
    raise RuntimeError(f"Uncovered completion for row {root}, mode {pair}, target {target}")


def render(pair):
    dep, prefix, lemma, test = (
        ("PathDual", "both", "dual", "dualCheck")
        if pair else ("PathTable", "rows", "checked", "check")
    )
    lines = [
        f"import order67_lean.master.{dep}",
        "namespace Erdos151.Order67.Master.Heads",
        "set_option maxHeartbeats 4000000",
        "set_option maxRecDepth 8192",
    ]
    if not pair:
        lines.append("")
    for target in range(2):
        for d in range(target, 6 if pair else 7):
            root = ((1 << d) - 1) << int(pair)
            cert = cover(root, pair, target)
            mode = str(bool(target)).lower() if pair else str(target)
            suffix = f"{target}{d}"
            name = prefix + suffix
            lines.append(f"def {name} : List Nat := [")
            lines.append(",\n".join(f"  {n}" for n in cert) + "]")
            lines.append(f"theorem {lemma}{suffix} : {test} {root} {mode} {name} = true := by decide +kernel")
            lines.append("")
    lines.append("end Erdos151.Order67.Master.Heads")
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    for mode, filename in [(False, "PathRows.lean"), (True, "PathPairs.lean")]:
        path = Path(__file__).with_name(filename)
        content = render(mode)
        if args.write:
            path.write_text(content)
        if content != path.read_text():
            raise SystemExit(f"{filename} differs from the fresh certificates")
        print(f"{filename} reproduced")
