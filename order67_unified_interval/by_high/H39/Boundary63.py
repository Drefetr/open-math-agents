"""Optional 63-edge replay. Usage matches Boundary62.py, including pinned inputs."""
from functools import cache
from itertools import combinations
from Boundary62 import bits, census, counts, exact, pc, settle, sign, templates

# Importing the original checker first verifies the prior bound and the inputs.
counts.clear()


def eleven(code):
    vertices = range(11)
    def edge(i, j):
        a, b = sorted((i, j))
        return (code >> (b*(b-1)//2+a)) & 1
    g = tuple(sum(1 << j for j in vertices if i != j and edge(i,j)) for i in vertices)
    degrees = tuple(map(pc, g))
    heavy = [max(9, d+2) for d in degrees]
    # Total degrees of W must sum to at most 62 + e(W).
    budget = 62 + pc(code)
    required_light = sum(heavy) - budget
    allowed = sum(1 << i for i in vertices if degrees[i] <= 6)
    if pc(allowed) < required_light:
        return

    @cache
    def compatible(i, mask, d):
        return (d, sign(g, g[i], mask)) in templates

    for light in range(2048):
        if light & ~allowed or pc(light) < required_light:
            continue
        if not all(compatible(i, light & g[i], 8) for i in bits(light)):
            continue
        minimum = [8 if light >> i & 1 else heavy[i] for i in vertices]
        for i in vertices:
            if minimum[i] == 9 and not compatible(i, light & g[i], 9):
                minimum[i] = 10
        left = budget - sum(minimum)
        if left < 0:
            continue
        counts["graph/light masks"] += 1
        nines = [i for i in vertices if minimum[i] == 9]
        for k in range(min(left,len(nines)) + 1):
            for larger in combinations(nines, k):
                counts["degree cases"] += 1
                options = {i: exact(g, g[i], light & g[i], minimum[i])
                           for i in vertices if minimum[i] < 10 and i not in larger}
                settle(g, options, range(1,2048))
    exact.cache_clear()


for line in census.read_text().splitlines():
    counts["W graphs"] += 1
    eleven(int(line.split()[1]))
print("Eleven outside X at budget 62", dict(counts), flush=True)
assert counts == {"W graphs":1001, "graph/light masks":3679, "degree cases":5981,
                  "verified colourings":29488}

# W of size twelve. Vertex type is (total degree minus eight, X contacts minus two).
def partitions(budget, upper=(4,4)):
    if not budget:
        yield ()
    for a in range(budget+1):
        for b in range(budget+1-a):
            if a+b and (a,b) <= upper:
                for rest in partitions(budget-a-b, (a,b)):
                    yield ((a,b),) + rest


def twelve(types):
    V = range(12)
    deg = [6+a-b for a,b in types]
    light = sum(1 << i for i in V if types[i][0] == 0)
    adj = [0] * 12
    nodes = 0

    def rec(i):
        nonlocal nodes
        nodes += 1
        assert i < 12, (types,adj)
        need = deg[i] - pc(adj[i])
        forced, free = [], []
        for j in range(i+1,12):
            r = deg[j] - pc(adj[j])
            if r > 11-i:
                return
            if r:
                (forced if r == 11-i else free).append(j)
        if need < len(forced) or need > len(forced)+len(free):
            return
        for extra in combinations(free, need-len(forced)):
            new = forced + list(extra)
            if any(j>i+1 and types[j]==types[j-1] and adj[j]==adj[j-1]
                   and j-1 not in new for j in new):
                continue
            # A pair of adjacent earlier common neighbours would complete K4.
            if any(adj[k] & adj[i] & adj[j] for j in new for k in bits(adj[i] & adj[j])):
                continue
            added = sum(1 << j for j in new)
            adj[i] |= added
            for j in new:
                adj[j] |= 1 << i
            ok = True
            if i and types[i]==types[i-1]:
                diff = (adj[i]^adj[i-1]) & ~(3 << (i-1))
                if (diff & -diff) & adj[i]:
                    ok = False
            for j in range(i+1):
                if not ok:
                    break
                if light >> j & 1:
                    L = adj[j] & light
                    if pc(L)>5 or any(pc(adj[k] & L)>1 for k in bits(L)):
                        ok = False
                        break
                # At most one future position means all edges of this link are fixed.
                a = types[j][0]
                if a<2 and pc(adj[j] >> (i+1))<=1 and (8+a, sign(adj,adj[j],light)) not in templates:
                    ok = False
            if ok:
                rec(i+1)
            for j in new:
                adj[j] ^= 1 << i
            adj[i] ^= added

    rec(0)
    return nodes


profiles = [p+((0,0),)*(12-len(p)) for k in (0,2,4) for p in partitions(k)]
print("Twelve outside X",len(profiles),"profiles,",sum(map(twelve,profiles)),"nodes")
