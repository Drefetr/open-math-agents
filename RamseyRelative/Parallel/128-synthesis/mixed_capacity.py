"""Small regressions for MixedCapacity. Standard library only."""
from itertools import product
from random import Random
from record_splits import e, pairs, conflicts, subsets, safe, rank

rng = Random(151)


def mixed():
    # One label pays directly. Two share a C5 with its designated
    # independent pair removed. The remaining sites are an edge and
    # an isolate carrying both names.
    names, v = {0, 1, 2}, set(range(3, 10))
    tested = nonfull = triangles = binding = 0
    for _ in range(160):
        edges = set()
        for edge in pairs(v | names):
            if edge <= names or rng.random() > .43:
                continue
            x, y = edge
            common = {z for z in (names | v)-edge if e(x, z) in edges and e(y, z) in edges}
            if not any(a in edges for a in pairs(common)):
                edges.add(edge)
        f = conflicts(v | names, edges)
        triangles += any(len(a) == 3 for a in f)
        p = rng.choice([1, 2])
        c = max(len(s)+(p-1)*len(s & names) for s in subsets(v | names) if safe(s, f))
        traces = [s for s in subsets(v) if safe(s, f) and c-len(s) < 3]
        rows = []
        for i in sorted(names):
            neigh = {x for x in v if e(x, i) in edges}
            need = []
            for s in traces:
                blocks = [a-{i} for a in f if i in a and a-{i} <= s]
                tau = next(len(y) for y in subsets(s & neigh) if all(y & b for b in blocks))
                if tau >= p:
                    need.append(s)
            for r in subsets(neigh):
                links = [a for a in edges if a <= r]
                iso = r-set().union(*links)
                if all(s & iso or not safe(s, links) for s in need):
                    rows.append(r)
                    nonfull += r != neigh
                    break
            assert len(rows) == i+1
        z = set(rows[0] | (rows[1] & rows[2]))
        for x in rows[1]-z:
            if any(e(x, y) in edges for y in rows[2]-z):
                z.add(x)
        sites = {10, 11, 12}
        out = {a for a in edges if a <= v-z} | {e(10, 11)}
        for s, r in zip(sorted(sites), [rows[1], rows[2], rows[1] | rows[2]]):
            out.update(e(s, x) for x in r-z)
        result = conflicts((v-z) | sites, out)
        assert {a for a in f if a <= v-z} <= result and e(10, 11) in result
        actual = rank((v-z) | sites, result)
        assert actual <= c-1
        binding += actual == c-1
        tested += 1
    assert binding and nonfull and triangles
    print("Mixed graphs, triangle cases, proper subrows, equalities:",
          tested, triangles, nonfull, binding)


def common_mask():
    # Two cyclic menus, each row is an edge of a five-cycle. Each
    # point occurs in at most 2 of 5 rows, and rho=5/2.
    menus = [[{x+a, (x+1) % 5+a} for x in range(5)] for a in (0, 2)]
    union = set(range(7))
    avg = sum(len(a | b) for a, b in product(*menus))/25
    supports = [set.union(*menu) for menu in menus]
    bound = min(len(y)+sum(len(u-y)*2/5 for u in supports) for y in subsets(union))
    assert avg <= bound and abs(bound-4) < 1e-9
    print("Independent physical mean and optimized mask bound:", avg, bound)


def robustness():
    # Actual enlarged selector, one symbol, p=1 and M(1)=2.
    u = set(range(4))
    aux = u.copy()
    edges = set()
    for t in [{i} for i in u]+[set()]:
        group = set(range(len(aux), len(aux)+3))
        edges.update(e(i, j) for i in group for j in aux-t)
        aux.update(group)
    # Evaluate ranks after subdivision by optimizing the old part.
    # Dropping an endpoint per occupied old edge never loses score.
    # For each T the extension chooses one point of each new path.
    for z in subsets(u):
        alive = u-z
        alpha = rank(aux-z, {a for a in edges if a <= aux-z})
        assert alpha == 3+bool(alive)
        if len(z) <= 2:
            assert all(len(row)*2 > len(alive) for row in subsets(alive)
                       if all(i in row for i in alive))
    # On three symbols use overlapping requirements {0,1},{1,2}.
    # Check the majority conclusion directly by counting available
    # choices outside an arbitrary row in each surviving fibre.
    for sizes in product(range(4, 7), repeat=3):
        for counts in product(*(range(s+1) for s in sizes)):
            can_avoid = {i for i in range(3) if sizes[i]-counts[i] >= 2}
            if all(can_avoid & r for r in [{0, 1}, {1, 2}]):
                continue
            heavy = {i for i in range(3) if 2*counts[i] > sizes[i]}
            assert {0, 1} <= heavy or {1, 2} <= heavy
    # Two units of released rank can fund five empty sites together.
    cycle = {e(i, (i+1) % 5) for i in range(5)}
    assert rank(set(range(5)), cycle) == 2
    assert len(cycle) > 2*2
    print("Surviving selector masks, majority, and pooled slack passed")


if __name__ == "__main__":
    mixed()
    common_mask()
    robustness()
