"""Check the 124-edge exclusion in Raise28.md."""
from itertools import combinations, combinations_with_replacement, product
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys
from Floor28 import SEEDS, forced

if not __debug__:
    raise RuntimeError("Assertions required")

pc = int.bit_count
A, B, C, D = 852473, 1000000, 20926, 2199
PAIR = {(8, 10): -220229, (8, 11): -298561, (8, 12): -374537,
        (9, 10): -132156, (9, 11): -183354, (9, 12): -226220,
        (10, 11): -6567, (10, 12): -25294}
MIX = {(2, 0): -63077, (2, 1): -74876, (2, 2): -63748,
       (3, 0): -70434, (3, 1): -78126, (3, 2): -121127,
       (4, 0): -33110, (4, 1): -95852}
RATES = {10: (0, 0, 0), 11: (0, 4399, 23748), 12: (3939, 0, 2315)}
CAP = {8: 17, 9: 17, 10: 17, 11: 16, 12: 8}


def price(d, j, p=0, l=0):
    if d > j:
        return -price(j, d, p, l)
    return MIX.get((p, l), 0) if (d, j) == (8, 9) else PAIR.get((d, j), 0)


def base(d):
    return A - (d - 8) * B - 3 * d * (C + D)


def large_terms(d, h):
    # h records degrees of all heavy neighbours. Return all possible
    # (sum of link degrees at large positions, 8-9, 8-large, 9-large).
    k = len(h)
    l = d - k
    if k < 2 or (k == 2 and min(h) < 11):
        return
    if k <= 3 and sum(h) <= 9 * k + 1:
        return
    if k == 4 and d == 10 and sum(h) <= 9 * k + 1:
        return
    if k >= 4:
        r = k - h.count(9)
        a = min(5, l) * (k - r)
        b = sum(min(j - 4, d - 4, l) for j in h if j >= 10)
        c = r * (k - r)
        t = sum(min(d, j) - 4 for j in h if j >= 10)
        yield min(t, b + c + 2 * (r*r // 4)), a, b, c
        return
    for bits in product((0, 1), repeat=k * (k - 1) // 2):
        G = [set() for i in h]
        for bit, (i, j) in zip(bits, combinations(range(k), 2)):
            if bit:
                G[i].add(j)
                G[j].add(i)
        if any(G[i] & G[j] for i in range(k) for j in G[i]):
            continue
        options = [range(max(0, 2-len(G[i])), min(l, min(d,j)-4-len(G[i]))+1)
                   for i, j in enumerate(h)]
        for c in product(*options):
            for v in range(k):
                other_heavy = sum(j != v and h[j] - (j in G[v]) > 8
                                  for j in range(k))
                if c[v] < d-9 or c[v] == d-9 and other_heavy >= 2:
                    continue
                lost = {v}
                while True:
                    extra = {i for i in range(k)
                             if c[i] + len(G[i] & lost) >= h[i] - 8}
                    if extra <= lost:
                        break
                    lost |= extra
                if len(lost) == k:
                    break
            else:
                large = [i for i in range(k) if h[i] >= 10]
                b = sum(c[i] for i in large)
                yield (sum(c[i] + len(G[i]) for i in large), sum(c)-b, b,
                       sum(h[j] == 9 for i in large for j in G[i]))


def big():
    for d in (10, 11, 12):
        scores = []
        for ns in combinations_with_replacement(range(8, 13), d):
            if sum(ns) - 8*d > CAP[d]:
                continue
            h = [j for j in ns if j >= 9]
            r = len(h) - h.count(9)
            fixed = base(d) + sum(price(d, j) for j in ns)
            fixed += 2 * D * (r*r // 4)
            for t, a, b, c in large_terms(d, h):
                extra = sum(x*y for x, y in zip(RATES[d], (a,b,c)))
                scores.append(fixed + C*t + extra)
        print("large degree, rows, maximum", d, len(scores), max(scores))
        assert max(scores) < 0
    lower = 28*A - 24*B + 6*(C+D)
    print("aggregate minimum", lower)
    assert lower > 0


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
        if removed > 124 - 65:
            return True
        closed += pc(z) == d
    return d == 8 and closed == 8


def small(path):
    assert sha256(path.read_bytes()).hexdigest() == SEEDS
    counts = {8: 0, 9: 0}
    for line in path.read_text().splitlines():
        d, *data = map(int, line.split())
        g = tuple(data[:d])
        h, _, f = data[d:d+3]
        assert pc(h) >= 1 and not f & ~h
        m = h ^ f
        sub = m
        while True:
            L = f | sub
            w = [(h >> j) & 1 for j in range(d)]
            fixed = base(d)
            choices = []
            for i, row in enumerate(g):
                p = pc(row)
                q = pc(row & L)
                if L >> i & 1:
                    fixed += (C+D)*2*p + D*q
                    gains = []
                    for j in range(10, 13):
                        a, b, c = RATES[j]
                        debit = a*pc(row & (h ^ L)) + b*q if d == 8 else c*q
                        gains.append(price(d, j) - debit)
                    choices.append((i, gains))
                else:
                    fixed += (C+D)*p + price(d, 8+w[i], p, pc(row & ~h))
            bound = [0] * (len(choices)+1)
            for i in reversed(range(len(choices))):
                bound[i] = bound[i+1] + max(choices[i][1])

            def visit(i, score, weight):
                if weight > CAP[d] or score + bound[i] < 0:
                    return
                if i == len(choices):
                    counts[d] += 1
                    assert ruled_out(g, w), (g, w, score)
                    return
                j, gains = choices[i]
                for delta, value in enumerate(gains):
                    w[j] = 2 + delta
                    visit(i+1, score + value, weight + delta)

            visit(0, fixed, pc(h)+pc(L))
            if not sub:
                break
            sub = (sub - 1) & m
    print("rows requiring closure", counts)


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
    print("H38 order-28 witness: at least 125 edges")
