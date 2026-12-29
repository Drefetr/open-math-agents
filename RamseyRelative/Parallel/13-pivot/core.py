"""Deterministic finite pieces of Host.md and the 05 section 4 example."""
from itertools import combinations, product
from collections import Counter

assert __debug__


def core():
    """Boundary, cores and extra g labels of Host section 2."""
    graph = {}
    colour = {}
    B = (0, 1)

    def edge(x, y, sign=None):
        assert x != y and (x, y) not in colour
        graph.setdefault(x, set()).add(y)
        graph.setdefault(y, set()).add(x)
        colour[x, y] = colour[y, x] = sign

    edge("r", "p")
    edge("p", "e")
    edge("e", "f")
    links = {(s, i) for s, i in product(B, repeat=2)}
    for s, i in links:
        edge("r", (s, i), s)
    for i, j in product(B, repeat=2):
        edge((0, i), (1, j), 1 ^ i ^ j)
    cores = []
    for shore in B:
        H = {(s, i, j): (shore, s, i, j)
             for s, i, j in product(B, B, range(4))}
        guards, slots = [], []
        for (s, i, j), x in H.items():
            edge(x, (shore, i), s)
            if j < 2:
                edge(x, (1-shore, j), i ^ j)
                if not i:
                    edge(x, H[s, 1, j], 1-s)
            if not s:
                y = H[1, 1-i, 1-j if j < 2 else j]
                edge(x, y)
                slots.append((x, y))
        for i, j, k in product(B, range(4), range(4)):
            if max(j, k) >= 2:
                g = ("guard", shore, i, j, k)
                guards.append(g)
                edge(g, (shore, 1-i))
                edge(g, H[0, i, j], 1)
                edge(g, H[1, i, k], 0)
                edge(H[0, i, j], H[1, i, k], 0)
        cores.append((slots, guards))
    requests = []
    for slots, guards in cores:
        for q in guards + [x for pair in slots for x in pair]:
            for a in graph[q] & links:
                for s in B:
                    if colour[q, a] in (None, s):
                        d = next(x for x in graph[a] & links if colour[a, x] == s)
                        requests.append((q, d, s))
    for j, (q, d, s) in enumerate(requests):
        t = s if d in graph[q] else None
        edge(("extra", j), q, t)
        edge(("extra", j), d, t)

    triangles = set()
    for (x, y), s in colour.items():
        both = graph[x] & graph[y]
        assert (s is None) == (not both)
        for z in both:
            assert not both & graph[z]
            assert {s, colour[y, z], colour[z, x]} == {0, 1}
            triangles.add(frozenset((x, y, z)))
    for q, d, s in requests:
        assert any(colour[q, v] in (s, None) and colour[d, v] in (s, None)
                   for v in graph[q] & graph[d])
    sizes = Counter()
    for shore, (slots, guards) in enumerate(cores):
        for taken in product((0, 1, 2), repeat=8):
            hs = {pair[i] for pair, i in zip(slots, taken) if i < 2}
            if len(hs) < 7:
                continue
            for omit in ([None] + guards if len(hs) == 8 else [None]):
                I = hs | (set(guards) - {omit})
                if any(graph[x] & graph[y] & I for x in hs for y in graph[x] & I):
                    continue
                assert len({x[1] for x in hs}) == 1
                blocked = sum(any(graph[x] & I & graph[1-shore, j] for x in hs
                                  if x in graph[1-shore, j]) for j in B)
                assert blocked >= len(I)-30
                sizes[len(I)] += 1
        for s in B:
            top = set(guards) | {pair[s] for pair in slots}
            assert all(colour[x, y] == 1-s for x in top for y in graph[x] & top)
            assert all(any(colour.get((x, (shore, i)), -1) in (None, s) for i in B)
                       for x in top)
    print("core: extra", len(requests), "triangles", len(triangles),
          "occupancies", sorted(sizes.items()))


def controls():
    # Check the binary separation used to assign hub neighbours.
    cases = 0
    for n in range(2, 101):
        for count in (1, n//2, n):
            covered = set()
            for bit in range(n.bit_length()):
                for value in (0, 1):
                    left = [q for q in range(count) if (q >> bit) & 1 == value]
                    right = [j for j in range(n) if (j >> bit) & 1 != value]
                    for i in range(0, len(left), 7):
                        for j in range(0, len(right), 7):
                            covered.update(product(left[i:i+7], right[j:j+7]))
            assert covered == {(q, j) for q in range(count) for j in range(n) if q != j}
            cases += 1
    print("hub block checks", cases)
    # Pinned 05 section 4. Star centre 0, leaves 1,2,3, isolates 4,5.
    N = [{1, 2, 3}, {0}, {0}, {0}, set(), set()]
    def independent(I):
        return not any(N[x] & I for x in I)
    tops = [set(I) for I in combinations(range(6), 5) if independent(set(I))]
    assert tops == [{1, 2, 3, 4, 5}]
    assert independent({1, 2, 3}) and not independent(N[1] | {2, 3})
    print("05 section 4: sole top", sorted(tops[0]), "proposed row", sorted(N[1] | {2, 3}),
          "contains edge 0-2")


if __name__ == "__main__":
    core()
    controls()
