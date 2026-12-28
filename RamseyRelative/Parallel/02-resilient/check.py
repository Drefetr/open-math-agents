"""Finite controls for README.md. Python 3.10+, standard library, no solver.

Penalty pairs are represented by their two triggers and their anchor indices.
Only forced choices have to be stored. No random separation is sampled.
"""

from itertools import combinations, product

BITS = range(2)
COLS = range(4)
BARE = -1


def boundary_and_cores():
    """Make the two shores with three disjoint local cores each."""
    adj, sign = [], {}

    def vertex():
        adj.append(set())
        return len(adj) - 1

    def edge(x, y, s=BARE):
        assert x != y and y not in adj[x]
        adj[x].add(y)
        adj[y].add(x)
        sign[x, y] = sign[y, x] = s

    def mate(j):
        return 1-j if j < 2 else j

    v, p = vertex(), vertex()
    shore = [[vertex(), vertex()] for _ in BITS]
    edge(v, p)
    for d in BITS:
        for x in shore[d]:
            edge(v, x, d)
    for i, j in product(BITS, repeat=2):
        edge(shore[0][i], shore[1][j], 1 ^ i ^ j)

    cores = [[], []]
    for d in BITS:
        a, c = shore[d], shore[1-d]
        for _ in range(3):
            h = {key: vertex() for key in product(BITS, BITS, COLS)}
            for (s, i, j), x in h.items():
                edge(x, a[i], s)
                if j < 2:
                    edge(x, c[j], i ^ j)
                    if not i:
                        edge(x, h[s, 1, j], 1-s)
                if not s:
                    edge(x, h[1, 1-i, mate(j)])
            slots = [(h[0, i, j], h[1, 1-i, mate(j)])
                     for i, j in product(BITS, COLS)]
            for i, j, k in product(BITS, COLS, COLS):
                if max(j, k) < 2:
                    continue
                g = vertex()
                u, w = h[0, i, j], h[1, i, k]
                edge(g, a[1-i])
                edge(u, w, 0)
                edge(g, u, 1)
                edge(g, w, 0)
                slots.append((g,))
            assert len(slots) == 32
            cores[d].append(slots)

    # Check actual triangles before adding any bare pair.
    triangles = []
    for (x, y), s in sign.items():
        if x >= y:
            continue
        common = adj[x] & adj[y]
        assert bool(common) == (s != BARE)
        for z in common:
            assert not common & adj[z]
            assert {s, sign[x, z], sign[y, z]} == {0, 1}
            if z > y:
                triangles.append({x, y, z})

    def safe(points):
        return (not any(sign[x, y] == BARE for x in points
                        for y in adj[x] & points)
                and all(not tri <= points for tri in triangles))

    possible = 0
    for d in BITS:
        for slots in cores[d]:
            full = []
            for selected in product(*slots):
                points = set(selected)
                if safe(points):
                    full.append(points)
                    assert all(not safe(points | {c}) for c in shore[1-d])
            assert len(full) == 2
            possible += len(full)
    print("Boundary and cores: vertices, edges, triangles, full safe choices",
          len(adj), len(sign)//2, len(triangles), possible)
    return adj, sign, shore, cores, vertex, edge


def block(graph, d, leaf_index=None):
    """Test one block on shore d, in both signs, with all single releases."""
    adj, sign, shore, cores, vertex, edge = graph
    a = shore[d]
    if leaf_index is None:
        slots = sum(cores[d], [])
    else:
        slots = [(vertex(),), (vertex(),)]
        for (x,) in slots:
            edge(x, a[leaf_index])
    base = {x for slot in slots for x in slot}
    cycles = [[vertex() for _ in range(5)] for _ in slots]
    decoys = sum(cycles, [])
    for cycle in cycles:
        for i in range(5):
            edge(cycle[i-1], cycle[i])
        assert all(not adj[x] & adj[y] for x, y in zip(cycle, cycle[1:]+cycle[:1]))
        assert not any(all(bits[i-1] != bits[i] for i in range(5))
                       for bits in product(BITS, repeat=5))

    # Pair j has endpoints 2j and 2j+1 in a separate index space.
    # Each trigger forbids its own endpoint. Check every prescribed edge
    # is safe to add by checking disjoint neighbours and distinct anchors.
    blocked = {x: set() for x in base | set(decoys)}
    count = 0

    def penalty(x, y, i):
        nonlocal count
        assert x != y and y not in adj[x] and a[i] != a[1-i]
        assert a[i] not in adj[x] and a[1-i] not in adj[y]
        assert x not in a and y not in a
        blocked[x].add(2*count)
        blocked[y].add(2*count+1)
        count += 1

    for x, y in combinations(decoys, 2):
        if y not in adj[x]:
            penalty(x, y, 0)
    for slot, cycle in zip(slots, cycles):
        for x in slot:
            i, = [i for i in BITS if a[i] in adj[x]]
            for y in cycle:
                penalty(x, y, 1-i)
    rank = count + len(slots)
    assert rank == (115176 if leaf_index is None else 47)

    def compulsory(chosen, s, projection):
        assert len(chosen) == len(slots)
        assert all(sign[x, y] not in (BARE, s)
                   for x in chosen for y in adj[x] & chosen)
        assert {x for x in chosen if all(sign.get((x, w)) not in (BARE, s)
                                         for w in a)} == projection
        denied = set().union(*(blocked[x] for x in chosen))
        assert all((e ^ 1) not in denied for e in denied)
        # Collect base labels and pair endpoints present in every completion.
        return (chosen & base) | {-(e ^ 1)-1 for e in denied}

    for s in BITS:
        full = {slot[s % len(slot)] for slot in slots}
        unavoidable = compulsory(full, s, set())
        for slot, cycle in zip(slots, cycles):
            forced = set()
            for y in cycle:
                choice = (full - set(slot)) | {y}
                forced |= compulsory(choice, s, {y})
            # A deletion can use this slot's backup iff all five
            # decoy witnesses have some completion avoiding that label.
            unavoidable &= forced
        assert not unavoidable

    if leaf_index is not None:
        best = [-1, -1, -1]
        for mask in range(1 << (len(base)+len(decoys))):
            chosen = {x for i, x in enumerate(sorted(base)+decoys) if mask >> i & 1}
            if any(adj[x] & chosen for x in chosen):
                continue
            denied = set().union(*(blocked[x] for x in chosen))
            lost = sum((e ^ 1) in denied for e in denied)//2
            size = len(chosen) + count - lost
            held = len(base & chosen)
            best[held] = max(best[held], size)
        assert best == [46, 47, 47]
    return rank, 2*(len(base)+2*count), 2*(1+len(decoys))


def paths(s):
    """Two s-vertex paths, every path pair and every single exceptional point."""
    q = range(2*s)
    edges = {(i, i+1) for i in q if (i+1) % s}
    pairs = [p for p in combinations(q, 2) if p not in edges]
    forced_by = [set() for _ in range(2*len(pairs))]
    for x in q:
        for j, (a, b) in enumerate(pairs):
            if x == a:
                forced_by[2*j+1].add(x)
            if x == b:
                forced_by[2*j].add(x)
    assert all(len(xs) == 1 for xs in forced_by)
    pins = [{start + x for start in (0, s)
             for x in (2*i, 2*((i+1) % (s//2))+1)} for i in range(s//2)]
    assert set.union(*pins) == set(q) and sum(map(len, pins)) == len(q)
    for i, contacts in enumerate(pins):
        assert not contacts & pins[i-1]
        assert not any(set(e) <= contacts for e in edges)
        for missing in q:
            assert any((b-a) % 2 and all((k, k+1) in edges for k in range(a, b))
                       and missing not in range(a, b+1)
                       for a, b in combinations(sorted(contacts), 2))
    print("Paths: s, pairs, endpoint releases, pin tests",
          s, len(pairs), len(forced_by), len(pins)*len(q))


def sites():
    vertices = "xyzuvwt"
    edges = {frozenset(e) for e in "xy yz xv zv yt uv vw wt tu".split()}
    assert {frozenset(x.translate(str.maketrans("xz", "zx")) for x in edge)
            for edge in edges} == edges
    sets = []
    for x in vertices:
        nbr = set.union(*(set(e) for e in edges if x in e)) - {x}
        assert not any(e <= nbr for e in edges)
        if x in "yv":
            assert nbr == (set("xzt") if x == "y" else set("xzuw"))
    for size in range(8):
        family = [set(S) for S in combinations(vertices, size)
                  if not any(e <= set(S) for e in edges)]
        sets.append(len(family))
        for S in family:
            if size >= 3 and not S & set("uw"):
                assert set("xz") <= S and size == 3
            if size == 2 and not S & set("xzuw"):
                assert S in [set("yv"), set("vt")]
    assert sets[4:] == [1, 0, 0, 0]
    print("Sites: independent sets by size", sets)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    sites()
    graph = boundary_and_cores()
    for kind in (None, 0, 1):
        rows = [block(graph, d, kind) for d in BITS]
        print("Block", kind, "rank, releases covered, witness patterns",
              rows[0][0], sum(r[1] for r in rows), sum(r[2] for r in rows))
    for s in (6, 8, 10):
        paths(s)
