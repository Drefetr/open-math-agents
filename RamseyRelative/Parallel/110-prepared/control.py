"""Independent finite controls for the two-copy construction of 110."""
from collections import Counter
from itertools import combinations

if not __debug__:
    raise RuntimeError("Enable assertions")


def edges(pairs):
    return {frozenset(pair) for pair in pairs}


def independent(vertices, graph):
    return not any(e <= vertices for e in graph)


def best(vertices, graph):
    """Try every subset of the available returns in the exposed graph."""
    return max(k for k in range(len(vertices) + 1)
               for subset in combinations(vertices, k) if independent(set(subset), graph))


# Two chorded cycles on 0–5 and 6–11 with a matching between copies.
cycle = [0, 2, 3, 1, 4, 5, 0]
local = edges(zip(cycle, cycle[1:])) | edges([(0, 1)])
cross = edges([(0, 9), (1, 8), (2, 6), (3, 7)])
graph = local | {frozenset(x + 6 for x in e) for e in local} | cross
assert len(graph) == 18
assert not any(edges(combinations(t, 2)) <= graph for t in combinations(range(12), 3))

# Check the exact primed endpoint and special rows on all eight retained sites.
ends = {2, 3, 8, 9}
retained = set(range(12)) - ends
assert {e for e in graph if e <= ends} == edges([(2, 3), (8, 9)])
l, d, t0, t1, r, s = {6}, {7}, {0}, {1}, {5}, {4}
expected = {2: l | t0, 3: d | t1, 8: l | t1, 9: d | t0, 0: r | t1, 1: s | t0}
for x, row in expected.items():
    assert {y for y in retained if frozenset((x, y)) in graph} == row
assert independent({4, 10}, graph)
assert not any(e & ends and e & {4, 10} for e in graph)

# On each input 0,1,2,3 represent u₀,v₀,u₁,v₁. On the right 4,5 represent r,s.
left = edges([(0, 1), (2, 3)])
right = left | edges([(4, 0), (4, 3), (5, 1), (5, 2), (4, 5)])
profile = Counter()
triples = Counter()
for mask in range(1 << 12):
    selected = {j for j in range(12) if mask >> j & 1}
    if not independent(selected, graph):
        continue
    P, Q, specials = set(), set(), []
    for i in range(2):
        c = {x % 6 for x in selected if x // 6 == i}
        if c & {0, 4}:
            P.add(2*i)
        if c & {1, 5}:
            P.add(2*i+1)
        if c & {2, 4}:
            Q.add(2*i)
        if c & {3, 5}:
            Q.add(2*i+1)
        if {0, 3, 4} <= c:
            specials.append((i, 4))
        if {1, 2, 5} <= c:
            specials.append((i, 5))
    assert len(specials) <= 1
    if specials:
        i, special = specials[0]
        triples[i, special] += 1
        Q.add(special)
        compatible = {x for x in range(4) if independent({x, special}, right)}
        assert independent({special} | (compatible & Q), right)
        assert best(P, left) + 1 + len(compatible & Q) >= len(selected)
    assert best(P, left) + best(Q, right) >= len(selected)
    profile[len(selected)] += 1

assert profile == dict(enumerate([1, 12, 48, 80, 56, 12]))
assert triples == {(i, s): 8 for i in (0, 1) for s in (4, 5)}
print("PASS 18 edges, 8 retained sites, 4096 masks,", sum(profile.values()), "independent")
print("By size", sorted(profile.items()))
print("By triple", sorted(triples.items()))
