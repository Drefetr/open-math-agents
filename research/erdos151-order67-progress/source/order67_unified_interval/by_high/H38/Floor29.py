"""Check the H=38 individual order-29 edge floor. See Floor29.md."""
from functools import lru_cache
from hashlib import sha256
from itertools import combinations_with_replacement
from math import prod
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("Run without -O")

SEEDS = "8e6bafd71376af18acdd2c91489f27a5ee7227054081c1977a6b2ceb8c7e7d5a"
A, B, C = 791993, 1000000, 22171
PAIR = {(8, 10): -210565,
 (8, 11): -274165,
 (8, 12): -340678,
 (9, 10): -96063,
 (9, 11): -248742,
 (9, 12): -299641,
 (10, 11): -38770,
 (10, 12): -38770}
MIX = {(2, 0): -57456,
 (2, 1): -77540,
 (2, 2): -44750,
 (3, 0): -65263,
 (3, 1): -110330,
 (3, 2): -186938,
 (4, 0): -35698,
 (4, 1): -142077}
pc = int.bit_count


def price(d, j, p=None, light=None):
    if d > j:
        return -price(j, d, p, light)
    if (d, j) == (8, 9):
        return MIX.get((p, light), 0)
    return PAIR.get((d, j), 0)


def base(d):
    return A - (d - 8) * B - 3 * d * C


@lru_cache(None)
def viable(g, v):
    """Omit v at a nine-centre, before additional forced deletions."""
    m = 511 ^ (1 << v)
    cuts = [0] * 512
    for s in range(1, 512):
        i = (s & -s).bit_length() - 1
        cuts[s] = cuts[s ^ (1 << i)] + pc(g[i] & s)
    return all(cuts[s] + cuts[m ^ s] >= 2 for s in range(512) if s & m == s)


def forced(g, v, w):
    if len(g) == 8 or not viable(g, v):
        return True
    # With eight surviving positions, one more loss is impossible.
    m = 511 ^ (1 << v)
    lights = 0
    for i, row in enumerate(g):
        if i != v:
            remaining = w[i] - ((row >> v) & 1)
            if remaining < 0:
                return True
            if remaining == 0:
                lights |= 1 << i
    return any(lights >> i & 1 and (pc(row & m) > 3 or pc(row & lights) > 1)
               for i, row in enumerate(g))


def ruled_out(g, w):
    d = len(g)
    closed = 0
    for v in range(d):
        if not forced(g, v, w):
            continue
        z = 1 << v
        removed = d + 7 + w[v]
        while True:
            old = z
            for i, row in enumerate(g):
                if z >> i & 1:
                    continue
                k = pc(row & z)
                if k >= w[i]:
                    removed += 7 + w[i] - k
                    z |= 1 << i
            if z == old:
                break
        if removed > 126 - 65:
            return True
        if pc(z) == d:
            if d == 8 and removed == 61 and 7 + w[v] - pc(g[v]) <= 8:
                return True
            closed += 1
    return closed >= 8


def small(path):
    assert sha256(path.read_bytes()).hexdigest() == SEEDS
    totals = {8: [0, 0], 9: [0, 0]}
    for line in path.read_text().splitlines():
        d, *data = map(int, line.split())
        g = tuple(data[:d])
        heavy, _, large = data[d:d+3]
        assert not large & ~heavy
        if d == 8:
            assert sum(map(pc, g)) // 2 - pc(heavy) - pc(large) <= 7
            assert pc(heavy) + pc(large) >= 4
        else:
            assert sum(map(pc, g)) // 2 - pc(heavy) - pc(large) <= 11
        options = []
        for i, row in enumerate(g):
            lo = ((heavy >> i) & 1) + ((large >> i) & 1)
            p = pc(row)
            choices = range(lo, 5 if lo else 1)
            options.append([(C * p * (1 + (w >= 2)) +
                             price(d, 8 + w, p, pc(row & ~heavy)), w)
                            for w in choices])
        totals[d][0] += prod(map(len, options))
        suffix = [0] * (d + 1)
        for i in reversed(range(d)):
            suffix[i] = suffix[i+1] + max(v for v, _ in options[i])
        weights = [0] * d

        def visit(i, score):
            if score + suffix[i] < 0:
                return
            if i == d:
                totals[d][1] += 1
                assert ruled_out(g, weights), (g, weights, score)
                return
            for gain, weights[i] in options[i]:
                visit(i+1, score + gain)

        visit(0, base(d))
    print("small degree, [assignments, requiring closure]", totals)
    assert totals == {8: [1909609, 28371], 9: [74166557, 85535]}



def big():
    for d in range(10, 13):
        scores = []
        for D in combinations_with_replacement(range(8, 13), d):
            h = d - D.count(8)
            if h < 2 or (d <= 11 and h == 2 and D[-2] < 11):
                continue
            scores.append(base(d) + sum(price(d, j) for j in D) +
                          C * sum(min(d, j) - 4 for j in D if j >= 10))
        print("large degree, histograms, maximum", d, len(scores), max(scores))
        assert max(scores) < 0
    print("aggregate minimum", 29 * A - 20 * B)
    assert 29 * A > 20 * B


if __name__ == "__main__":
    big()
    if len(sys.argv) == 2:
        small(Path(sys.argv[1]))
    else:
        assert len(sys.argv) == 1
        source = Path(__file__).resolve().parents[2] / "critical_transfer/round3/Seeds.py"
        with TemporaryDirectory() as tmp:
            target = Path(tmp) / "seeds"
            subprocess.run([sys.executable, "-B", str(source), str(target)], check=True)
            small(target)
    print("H38 order-29 witness: at least 127 edges")
