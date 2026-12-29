"""Independent checker for Rows.txt and the local lemmas. No producer imports."""
import itertools
from pathlib import Path

if not __debug__:
    raise RuntimeError("assertions must be enabled")

root = Path(__file__).parent
proof = (root / "Rows.txt").read_text().splitlines()
assert [s for s in proof if " requires " not in s] == (root / "Checks.txt").read_text().splitlines()
recorded = [s for s in proof if " requires " in s]
assert len(set(recorded)) == len(recorded) == 144

# Literal unsplit clause lists. Character j of a word is the value at j.
examples = {
    "pentagons": ("010 121 230 341 400 051 560 671 780 801", [5] * 10),
    "four-paths": ("020 211 031 310 040 451 510 061 670 711", [2] * 4 + [3] * 6),
    "short": ("010 041 420 051 530 161 620 171 730 231", [9] + [2] * 8 + [9]),
    "long": ("011 040 421 051 530 161 620 170 731 230", [1, 6, 6, 2, 2, 2, 2, 6, 6, 1]),
}
verified = set()
for name, (data, counts) in examples.items():
    edges = [tuple(map(int, triple)) for triple in data.split()]
    size = max(max(edge) for edge in edges) + 1
    # A bit per complete assignment. A clause excludes its monochrome assignments.
    words = range(1 << size)
    all_bits = (1 << len(words)) - 1
    ones = [sum(1 << w for w in words if w & (1 << v)) for v in range(size)]

    def fails(j, flip=False):
        x, y, i = edges[j]
        return (ones[x] & ones[y]) if i ^ flip else (all_bits ^ (ones[x] | ones[y]))

    def allowed(omit=(), invert=()):
        a = all_bits
        for j in range(10):
            if j not in omit:
                a &= ~fails(j, j in invert)
        return a

    assert not allowed()
    for r in (1, 2):
        for ids in itertools.combinations(range(10), r):
            assert bool(allowed(invert=ids)) == (name != "long" or ids != (0, 9))
    for j, edge in enumerate(edges):
        a = allowed(omit=(j,))
        assert a.bit_count() == counts[j] and a & ~fails(j) == 0
        x, y, i = edge
        for w in words:
            if not (a >> w) & 1:
                continue
            word = format(w, "0%db" % size)[::-1]
            own = [v for v in range(size) if int(word[v]) == i]
            other = [v for v in range(size) if v not in own]
            answers = []
            for h in (x, y):
                z = sorted(u + v - h for u, v, s in edges if s != i and h in (u, v)
                           and u + v - h in other)
                assert z
                answers.append((h, z))
            verified.add(f"{name} {edge} {word} own {own} opposite {other} "
                         f"requires {(x, y)} drops {answers}")
assert set(recorded) == verified
print("verified 144 full words and private lists, 220 re-signings")

# Independent cyclic bit shifts. Check every support in the local certificate.
V = (1 << 13) - 1


def rotate(m, n):
    return ((m << n) & V) | (m >> (13 - n))


def induce(m):
    return sum((m & rotate(m, s)).bit_count() for s in (1, 5))


def points(indices):
    return sum(1 << i for i in indices)


def neighbours(m):
    return rotate(m, 1) | rotate(m, 5) | rotate(m, 8) | rotate(m, 12)


masks = range(V + 1)
ind = {m for m in masks if not induce(m)}
assert len(ind) == 183 and max(map(int.bit_count, ind)) == 4
for v in range(13):
    ns = neighbours(1 << v)
    assert ns in ind and (ns | neighbours(ns)) == V
tops = [m for m in ind if m.bit_count() == 4]
X, Y, gaps = points([6, 8, 10, 12]), points([7, 9, 11]), points([0, 5])
assert X in ind and Y in ind and not X & Y
assert X | neighbours(X) == V and Y | neighbours(Y) == V ^ gaps
assert all(neighbours(t) == V ^ t and t & (X | Y) for t in tops)
zero = [m for m in tops if not m & Y]
one = [m for m in tops if not m & X]
assert [len(tops), len(zero), len(one)] == [39, 14, 11]
hit = points([1, 4, 7, 8, 10, 11])
assert induce(hit) == 2 and all(t & hit for t in zero + one)
assert all(any(t & (1 << v) for t in zero + one) for v in range(13))
cases = [0] * 4
clean = 0
for m in masks:
    if induce(m) <= 1:
        off = any(not m & t for t in zero)
        on = any(not m & t for t in one)
        cases[off + 2 * on] += 1
        if not off:
            assert m & X and (induce(m) or (m & X).bit_count() > 1)
        if not on:
            assert m & Y and (induce(m) or (m & Y).bit_count() > 1)
        if m in ind and (not m & X or not on):
            assert any(not (m | gaps) & t for t in zero)
            clean += 1
assert cases == [0, 89, 44, 466] and clean == 76
# Actually match occupied classes to distinct rows instead of counting hits.
local = [points(map(int, row.split())) for row in
         ["0 7 9 11", "1 5 8 12", "2 6 8 12", "3 6 10 12", "4 6 8 10"]]
D = points([5, 7, 9, 11])
assert D in tops and D & 31 == 0
assert all(t in tops and t & 31 == 1 << h for h, t in enumerate(local))
hist = [0] * 5
for m in ind:
    if not m & D:
        vs = [i for i in range(13) if m & (1 << i)]
        hist[len(vs)] += 1
        assert any(all(t & (1 << i) for i, t in zip(vs, p))
                   for p in itertools.permutations(local, len(vs)))
assert hist == [1, 9, 26, 29, 11]
assert 5 * 24**64 < 25**64
print("verified 8192 switch masks, 76 local matchings, strict endpoint margin")
