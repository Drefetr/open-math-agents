"""Two cycles, y = 1 and m = n = 2. Run with python3 -B control.py."""

from collections import Counter
from functools import lru_cache
from itertools import combinations

if not __debug__:
    raise RuntimeError("run without -O")

A = tuple(f"A{i}" for i in range(5))
D = tuple(f"D{i}" for i in range(5))
T = frozenset(A + D)
X = frozenset(("x", "x*", "z", "z*", "w"))
W = frozenset(("x", "z"))
V = T | X | {"b"}
rows = {"x": {A[0], A[2], D[3]}, "z": {D[0], D[2], A[3]}}


def graph(repair):
    edges = set()

    def join(v, neighbours):
        edges.update(frozenset((v, u)) for u in neighbours)

    for cycle, other, apex in ((A, D, "x"), (D, A, "z")):
        for i, v in enumerate(cycle):
            join(v, [cycle[(i + 1) % 5]])
        join(other[4], [cycle[0], cycle[2]])
        join(apex + "*", cycle)
        join(apex, rows[apex] if repair else cycle)
    join("w", T - {A[4], D[4]})
    join("b", X)
    return edges


def subsets(points, k):
    return map(frozenset, combinations(sorted(points), k))


def classify(points, edges):
    triangles = {q for q in subsets(points, 3) if all(e in edges for e in subsets(q, 2))}
    assert not any(all(e in edges for e in subsets(q, 2)) for q in subsets(points, 4))
    marked = {e for q in triangles for e in subsets(q, 2)}
    return triangles, marked, edges - marked


def test_ranks(name, points, edges):
    triangles, marked, bare = classify(points, edges)
    forbidden = sorted(bare | triangles, key=lambda q: (len(q), sorted(q)))

    @lru_cache(None)
    def rank(domain):
        # A forbidden set wholly inside the domain must lose some member.
        for f in forbidden:
            if f <= domain:
                return max(rank(domain - {v}) for v in f)
        return len(domain)

    # Independent enumeration. Every selected edge needs an ambient common
    # neighbour and must have no selected common neighbour.
    nbr = {u: {v for v in points if {u, v} in edges} for u in points}
    support = [(frozenset((u, v)), nbr[u] & nbr[v]) for u, v in edges]
    safe = [s for k in range(len(points) + 1) for s in subsets(points, k)
            if all(not e <= s or (c and not c & s) for e, c in support)]
    hist = Counter(map(len, safe))
    print(name, "edges/triangles/marks", len(edges), len(triangles), len(marked),
          "safe counts", *(hist[k] for k in range(max(hist) + 1)))
    cap = 9 if points == V else 8
    for domain, expected in ((points, cap), (points - {"b"}, cap), (T, 8)):
        assert rank(domain) == max(len(s) for s in safe if s <= domain) == expected
    assert [s for s in safe if s <= T and len(s) == 8] == [T - {A[4], D[4]}]
    return triangles, marked, bare, [s for s in safe if s <= T]


old, new = graph(False), graph(True)
H = V - W - {"b"}
core = {e for e in old if e <= H}
assert core == {e for e in new if e <= H}
ot, om, ob, _ = test_ranks("original", V, old)
ht, hm, hb, traces = test_ranks("remainder", H, core)
nt, nm, nb, _ = test_ranks("repaired", V, new)
assert nt == ht and nm == hm < om and nb & core == hb
assert len(om) - len(nm) == 10

# The old marked component spans the shore. Both versions keep the bare twin.
reached = {"w"}
while True:
    step = reached.union(*(e for e in om if e & reached))
    if step == reached:
        break
    reached = step
assert reached == V - {"b"}
for edges, bare in ((old, ob), (new, nb)):
    assert {e for e in edges if "b" in e} == {frozenset(("b", x)) for x in X} <= bare
    assert not any(e <= X for e in edges)

# Test (6) of 62 at y = 1 forbids even one omitted contact. Consequently
# all three rows of that test would be empty and cannot hit the surviving top.
assert all(any({t, x} in core for x in X - W) for t in T)
for i, cycle in (("x", A), ("z", D)):
    link = {q - {i} for q in ot if i in q}
    assert link == {e for e in core if e <= set(cycle)} <= hm
    assert len(link) == 5
    assert not any(e <= rows[i] for e in core)
    assert all({i, t} in nb for t in rows[i])
    assert not any(all(e & s for e in link) and not any(e <= s for e in link)
                   for k in range(6) for s in subsets(cycle, k))

for s in traces:
    blocked = sum(any(q <= s | {i} for q in ot if i in q) for i in W)
    assert blocked <= sum(bool(row & s) for row in rows.values())
print("checked", len(traces), "safe T traces")

# Literal unions, the compatibility graph, and a spanning forest.
def neighbours(u, points, edges):
    return {v for v in points if {u, v} in edges}


def mergeable(pair):
    row = set.union(*(neighbours(u, T, old) for u in pair))
    return (not any(t <= row for t in ot)
            and not any(e <= row for e in ob)
            and all(not neighbours(t, row, old)
                    for u in pair for t in neighbours(u, T, ob)))


forest = {e for e in subsets(X, 2) if mergeable(e)}
assert forest == {frozenset((x, x + "*")) for x in W}
groups = {"+".join(sorted(pair)): pair for pair in forest}
points = T | groups.keys()
compressed = {e for e in old if e <= T}
for label, pair in groups.items():
    for x in pair:
        compressed.update(frozenset((label, t)) for t in neighbours(x, T, old))

# Work directly with subsets and separately with the original link obstructions.
ct, cm, cb = classify(points, compressed)
assert {e for e in cm if e <= T} == {e for e in om if e <= T}
witnesses = {frozenset((a, b)): neighbours(a, V, old) & neighbours(b, V, old)
             for a, b in old}
hist = Counter()
for k in range(len(points) + 1):
    for choice in subsets(points, k):
        if any(f <= choice for f in ct | cb):
            continue
        hist[k] += 1
        chosen = choice & groups.keys()
        returned = choice & T
        if chosen:
            returned = returned.union(*(groups[i] for i in chosen))
        else:
            returned = returned | {"b"}
        assert len(returned) >= k + 1
        assert all(not e <= returned or (support and not support & returned)
                   for e, support in witnesses.items())
assert max(hist) == 8
print("compressed", "edges/triangles/marks", len(compressed), len(ct), len(cm),
      "safe counts", *(hist[k] for k in range(max(hist) + 1)))


def bits(n):
    return [1 << i for i in range(n)]


def union(labels):
    value = 0
    for label in labels:
        value |= label
    return value


def packing_and_cover(n, j):
    """All allowed families of (j+1)-sets. Check (8) by two recurrences."""
    labels = bits(n)
    groups = [union(t) for t in combinations(labels, j + 1)]
    indices = bits(len(groups))
    block_cost = []
    for block in range(1 << n):
        if block.bit_count() > j:
            contains = union(i for i, g in zip(indices, groups) if not g & ~block)
            block_cost.append((contains, block.bit_count() - j))
    # No repeated group can pass, since each has size exactly j+1.
    pack = [0]
    cover = [0]
    for family in range(1, 1 << len(groups)):
        sub = [family ^ i for i in indices if i & family]
        size = family.bit_count()
        covered = union(g for i, g in zip(indices, groups) if i & family)
        # Each immediate subfamily has already been tested against all subsets.
        passes = covered.bit_count() >= size + j and all(pack[f] == size-1 for f in sub)
        pack.append(size if passes else max(pack[f] for f in sub))
        cover.append(min(cost + cover[family & ~b] for b, cost in block_cost if b & family))
        assert pack[-1] == cover[-1]
    return len(pack)


def check_single_drop(n):
    """Check (5) on all pair graphs, with singleton rows and repetitions."""
    from itertools import combinations_with_replacement

    labels = bits(n)
    pairs = [u | v for u, v in combinations(labels, 2)]
    count = 0
    for mask in range(1 << len(pairs)):
        allowed = [pair for i, pair in enumerate(pairs) if mask & (1 << i)]
        parts = labels[:]
        for pair in allowed:
            parts = [b for b in parts if not b & pair] + [union(b for b in parts if b & pair)]
        sizes = sorted(b.bit_count() for b in parts)
        for s in range(n):
            d = max(i for i in range(len(parts) + 1) if sum(sizes[:i]) <= s)
            # Empty groups can be enlarged to singletons.
            def valid(seq):
                return all(union(sub).bit_count() > k
                           for k in range(s+1, len(seq)+1) for sub in combinations(seq, k))

            got = max(k for k in range(n) if any(
                valid(seq) for seq in combinations_with_replacement(labels + allowed, k)))
            assert got == n - len(parts) + d
            count += 1
    return count


print("single drop cases", check_single_drop(4))
print("packing/cover families", *(packing_and_cover(5, j) for j in range(1, 5)))
