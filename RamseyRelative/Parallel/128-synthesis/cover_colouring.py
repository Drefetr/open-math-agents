"""Local and composed tests for CoverColouring. Standard library only."""
from itertools import product
from random import Random
from record_splits import e, pairs, conflicts, safe, subsets, rank

rng = Random(151)


def module():
    # Compute rank conditional on actual selected representatives, including
    # triangle tips that are not themselves selected.
    ext = set(range(18))-{6, 7}
    g = {e(i, i+1) for i in range(5)} | {e(0, 16), e(5, 17)}
    for i, j in enumerate((0, 1, 3, 4)):
        g.update([e(8+i, j), e(8+i, j+1), e(8+i, 12+i)])
    rows = [set(range(6))-s for s in ({2}, {3}, {2, 3})]+[{1, 4}, set(range(6))]
    for i, j in product(range(5), repeat=2):
        edges = g | {e(x, z) for x, row in [(6, rows[i]), (7, rows[j])] for z in row}
        bad = conflicts(ext | {6, 7}, edges)
        result = {}
        for s in subsets([6, 7]):
            result[s] = rank(ext, {z-s for z in bad if z <= ext | s})
        if i == j == 4:
            assert result[frozenset()] == 10
            assert all(a == 8 for s, a in result.items() if s)
        if i == j == 3:
            assert result[frozenset()] == 9
            assert all(a == 7 for s, a in result.items() if s)
        if i < 3 and j < 3:
            for s, a in result.items():
                active = {b for x, b in [(6, i), (7, j)] if x in s and b < 2}
                assert a == 9-int(len(active) == 2)
    return 25


def composed():
    path = {e(i, i+1) for i in range(3)}
    for a, b in product([False, True], repeat=2):
        v = set(range(4))-({0} if a else set())-({3} if b else set())
        assert rank(v, {z for z in path if z <= v}) == 2-int(a and b)
    checks = 0
    for _ in range(120):
        h = rng.randrange(2, 6)
        d = rng.randrange(2, 6)
        J = set()
        for edge in pairs(range(h)):
            x, y = edge
            if rng.random() < .6 and not any(e(x, z) in J and e(y, z) in J
                                             for z in set(range(h))-edge):
                J.add(edge)
        # Random binary tree, with individual sets of leaves as its nodes.
        blocks = rng.randrange(1, 5)
        nodes = [{i} for i in range(blocks)]
        splits = []
        while len(nodes) > 1:
            rng.shuffle(nodes)
            x, y = nodes.pop(), nodes.pop()
            splits.append((x, y))
            nodes.append(x | y)
        labels = rng.sample(list(product(range(blocks), range(h))), min(8, blocks*h))
        words = {x: rng.randrange(1 << d) for x in labels}
        proper = all(words[x] != words[y] for x, y in pairs(labels)
                     if x[0] == y[0] and e(x[1], y[1]) in J)
        good = True
        for s in subsets(labels)[1:]:
            occupied = {x[0] for x in s}
            branching = sum(bool(x & occupied and y & occupied) for x, y in splits)
            assert branching == len(occupied)-1
            c = branching + sum(x[0] == y[0] and e(x[1], y[1]) not in J for x, y in pairs(s))
            varied = sum(len({(words[x] >> i) & 1 for x in s}) == 2 for i in range(d))
            assert len(s)-2 <= 2*c
            assert 2*d+4*d*c-len(s) >= (2*d-2)*(len(s)-1)
            good &= len(s)-varied-4*d*c <= 1
            assert len(s)-2*d-4*d*c <= 1
            checks += 1
        assert good == proper
    return checks


def components():
    tests = 0
    for _ in range(100):
        v = set(range(7))
        g = set()
        for edge in pairs(v):
            x, y = edge
            if rng.random() < .42 and not any(e(x, z) in g and e(y, z) in g for z in v-edge):
                g.add(edge)
        f = {a for a in g if rng.random() < .25}
        s = {a for a in g-f if rng.random() < .8}
        w = set().union(*s)
        for row in subsets(w):
            if not safe(row, f):
                continue
            isolated = row-set().union(*(a for a in g if a <= row))
            direct = all(a <= row or a & isolated for a in s)
            # Any partially kept component has alternating membership and
            # each of its kept points is isolated in the full induced row.
            todo = set(w)
            by_component = True
            while todo:
                comp = {next(iter(todo))}
                while True:
                    new = comp | set().union(*(a for a in s if a & comp))
                    if new == comp:
                        break
                    comp = new
                todo -= comp
                if not comp <= row:
                    by_component &= (comp & row <= isolated and
                                     all(len(a & row) == 1 for a in s if a <= comp))
            assert direct == by_component
            tests += 1
    return tests


def trees():
    for trial in range(200):
        n = rng.randint(1, 30)
        cycle = rng.randint(0, n)
        # Arcs carry arbitrary endpoint shore labels. At most one node,
        # the tree root, needs to be kept whole.
        arrows = [((i-1) % cycle, i) for i in range(cycle)]
        arrows += [(rng.randrange(i), i) for i in range(max(1, cycle), n)]
        edges = [(a, rng.randrange(2), b, rng.randrange(2)) for a, b in arrows]
        keep = {b: 1-side for _, _, b, side in edges}
        assert all(keep.get(a, i) != i or keep.get(b, j) != j for a, i, b, j in edges)
        r, eta = rng.randint(1, 15), rng.randint(0, 100)
        h = rng.randint(0, eta)
        q = eta+2*(r-1)
        for count in range(2, 16):
            assert h+count*((eta-h)//2) <= q*(count-1)-(r-1)*count


if __name__ == "__main__":
    trees()
    print("Module pairs, simultaneous selections, component rows:", module(), composed(), components())
