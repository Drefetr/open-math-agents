"""Finite controls for 93. Python 3, no search engine or dependencies."""
from functools import cache
from itertools import combinations, permutations
from pathlib import Path
import re
import sys

if not __debug__:
    sys.exit("Run with assertions enabled")


def subsets(xs):
    xs = tuple(xs)
    for k in range(len(xs)+1):
        for s in combinations(xs, k):
            yield frozenset(s)


def unhex(s):
    return frozenset(int(c, 16) for c in s)


def adjacency(n, edges):
    g = [set() for _ in range(n)]
    for x, y in edges:
        assert x != y and y not in g[x]
        g[x].add(y)
        g[y].add(x)
    return tuple(map(frozenset, g))


def literal(names):
    return tuple(map(unhex, names.split()))


def audit(g, name, restore):
    for x, nx in enumerate(g):
        assert x not in nx
        for y in nx:
            assert x in g[y] and not nx & g[y]
    hist = [0]*(len(g)+1)
    for s in subsets(range(len(g))):
        if all(not g[i] & s for i in s):
            hist[len(s)] += 1
            assert len(s) <= 2 + restore(s), (name, s)
    print(name, *(n for n in hist if n))


# Independent second computation on induced vertex sets.
def solver(g):
    @cache
    def alpha(v):
        if not v:
            return 0
        x = max(v, key=lambda i: len(g[i] & v))
        w = v - {x}
        return max(alpha(w), 1 + alpha(w - g[x]))
    return alpha


def triples():
    edges = [(0, 1), (2, 3)]

    def single(x):
        return 4 + 3*x

    def pair(x, y):
        return single(x) + 1 + y % 2

    for x in range(4):
        edges.append((x, single(x)))
        for y in range(4):
            if x//2 != y//2:
                edges.extend([(x ^ 1, pair(x, y)), (y, pair(x, y)),
                              (single(x), pair(y, x ^ 1))])
                if x < y:
                    edges.append((pair(x, y), pair(y, x)))
            elif x < y:
                edges.append((single(x), single(y)))
                for z in range(4):
                    if z//2 != x//2:
                        edges.append((pair(x, z), pair(y, z ^ 1)))
    g = adjacency(16, edges)
    src = Path(__file__).with_name("Shared93.lean").read_text()
    rows = re.findall(r"^  \| (\d+) => \[([0-9, ]+)\]$", src, re.M)
    assert rows == [(str(i), ", ".join(map(str, sorted(ns)))) for i, ns in enumerate(g)]
    audit(g, "four groups", lambda s: len({(i-4)//3 for i in s if i >= 4}))
    alpha = solver(g)
    for p in subsets(range(4)):
        sites = frozenset(i for i in range(16) if i < 4 or (i-4)//3 in p)
        assert alpha(sites) == 2+len(p)
    # Test every permutation preserving the two edges, without reducing the masks.
    for perm in permutations(range(4)):
        if not all(perm[x ^ 1] == perm[x] ^ 1 for x in range(4)):
            continue
        f = dict(enumerate(perm))
        for x in range(4):
            f[single(x)] = single(perm[x])
            for y in range(4):
                if x//2 != y//2:
                    f[pair(x, y)] = pair(perm[x], perm[y])
        assert all({f[j] for j in g[i]} == g[f[i]] for i in range(16))
    for i in range(4):
        a = set(range(single(i), single(i)+3))
        assert all(not g[x] & a for x in a)
        for j in range(i):
            b = set(range(single(j), single(j)+3))
            assert all(len(g[x] & b) == 1 for x in a)
            assert all(len(g[x] & a) == 1 for x in b)
    print("Lean table, 16 profiles and 8 symmetries OK")


def path():
    edges = "15 06 35 67 69 3D 1C 6C 0D 39 89 6B 8B 12 29 3A 02 4B 0A 34 24 1B 37 08 BD 4C 27"
    tables = Path(__file__).with_name("README.md").read_text().split("~~~text")
    assert tables[1].split("~~~")[0].split() == edges.split()
    g = adjacency(14, [tuple(unhex(e)) for e in edges.split()])

    def restore(s):
        b, d = bool(s & {7, 8}), bool(s & {12, 13})
        a = bool(s & {4, 5}) or (6 in s and b)
        e = bool(s & {9, 10}) or (11 in s and d)
        return max(int(3 in s), sum((a, b, d, e)))

    audit(g, "path", restore)
    # Reconstruct from neighbourhoods. Atoms are nonempty incidence types
    # of one exterior vertex. Consecutive letters along D-A-E-B cannot meet.
    h = literal("268AD 25BC 01479 4579AD 23BC 13 079BC 236 09B 2368 03 1468D 146 03B")
    assert h == g
    alpha = solver(h)
    types = "Z A B E D AB BD DE".split()
    centre, a, b, e, d = [{u for u in types if x in u} for x in "ZABED"]
    rows = [set(), set(), set(), centre, a, a, a-b, b, b, e, e, e-d, d, d]
    assert all(not (rows[i] & rows[j]) for i in range(14) for j in h[i])
    caps = {}
    for met in subsets(types):
        live = frozenset(i for i, row in enumerate(rows) if not row & met)
        old = max(int("Z" not in met), sum(not row & met for row in (a, b, e, d)))
        caps[met] = alpha(live)
        assert caps[met] == 2+old
    rev = str.maketrans("DAEB", "BEAD")
    for met in caps:
        reverse = frozenset("".join(sorted(s.translate(rev))) for s in met)
        assert caps[met] == caps[reverse]
    print("path 256 exterior masks and reversal OK")

    # Check the paper partition table literally. Blocks are singletons,
    # edges or induced pentagons, listed as sets, with site 3 excluded.
    cert = """
      0126B        0126C.D       0A.1269B     0A.1269C.BD
      0128B.7      08.1C.27.D    0A.1289B.7   0A.1C.27.89.BD
      0246B.15     0246C.15.D    0A.15.2469B  0A.15.2469C.BD
      0248B.15.67  08.15.2467C.D 0A.15.2467B.89 0A.15.2467C.89.BD
    """
    cols = list(map(unhex, ["B", "CD", "9AB", "9ABCD"]))
    lines = list(map(unhex, ["6", "78", "456", "45678"]))
    paper = tables[2].split("~~~")[0].strip().splitlines()
    assert [token for line in paper[1:] for token in line.split()[1:]] == cert.split()
    assert len(cert.split()) == 16
    for k, token in enumerate(cert.split()):
        i, j = divmod(k, 4)
        blocks = list(map(unhex, token.split(".")))
        target = {0, 1, 2} | lines[i] | cols[j]
        assert set.union(set(), *blocks) == target
        assert sum(map(len, blocks)) == len(target)
        assert sum(alpha(s) for s in blocks) == 2 + i.bit_count() + j.bit_count()
        for s in blocks:
            assert all(len(g[v] & s) == {1: 0, 2: 1, 5: 2}[len(s)] for v in s)
    print("path 16 partitions OK")


def matching():
    g = tuple(frozenset((i+j) % 13 for j in (-5, -1, 1, 5)) for i in range(13))
    groups = literal("15 026 48 379")
    first, second = groups[0] | groups[1], groups[2] | groups[3]
    audit(g, "two edges", lambda s: int(bool(s & first)) + int(bool(s & second)))
    assert all(not (g[i] & a) for a in groups for i in a)
    alpha = solver(g)
    for hit in subsets(range(4)):
        alive = frozenset(range(13)).difference(*(groups[i] for i in hit))
        assert alpha(alive) == 2 + int(not {0, 1} <= hit) + int(not {2, 3} <= hit)
    print("two edges 16 masks OK")


def small_orders():
    # Graph on two copies of Z/11 and an explicit graph on 27 labels.
    layers = [(0, 0, (1, 3)), (1, 1, (1, 4)), (0, 1, (0, 5))]
    g22 = adjacency(22, [(11*a+i, 11*b+(i+z) % 11)
                         for a, b, shifts in layers for i in range(11) for z in shifts])
    masks = (79701508, 6580228, 589923, 72420384, 24187904, 50336396, 3184900,
             68853792, 38543424, 2443297, 34373657, 50856522, 680048, 70019,
             101749250, 12666048, 172572, 40177792, 17958658, 8396164, 8667352,
             75629138, 164123, 54034433, 75761712, 8539424, 18890889)
    assert len(masks) == 27 and all(0 <= m < 1 << 27 for m in masks)
    g27 = tuple(frozenset(i for i in range(27) if m >> i & 1) for m in masks)
    for g, k in ((g22, 6), (g27, 7)):
        v = frozenset(range(len(g)))
        assert all(i not in g[i] and all(i in g[j] and not g[i] & g[j] for j in g[i])
                   for i in v)
        assert solver(g)(v) == k
        # Second method. Enumerate all increasing independent lists.
        hist = [0]*(k+1)

        def extend(size, available):
            assert size <= k
            hist[size] += 1
            for x in available:
                extend(size+1, [y for y in available if y > x and y not in g[x]])

        extend(0, sorted(v))
        assert hist[k] > 0
        print("order", len(g), "counts", *hist)


if __name__ == "__main__":
    triples()
    path()
    matching()
    small_orders()
