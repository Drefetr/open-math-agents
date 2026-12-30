"""Finite checks for ForestReturns.md. Run with assertions enabled."""
from itertools import product
from boundary_gain import conflicts, points, subsets, rank_function
from joint_precolouring import base, bits, edge, neighbours, projection


def family(m, switched, exception=False):
    graph = set(base)
    t, s = 2772, 2899
    match = {}
    root, start = 7, 12
    if switched:
        # a, b, p, q
        graph.update(bits(i, j) for i, j in ((7, 12), (0, 12), (12, 13),
                                             (1, 13), (13, 14), (1, 14), (14, 15)))
        t |= bits(13, 15)
        s |= bits(12, 14)
        match.update({1 << 12: 1 << 13, 1 << 14: 1 << 15})
        root, start = 15, 16
    w = 0
    arms = []
    for j in range(m):
        a, b, c, d, *cycle = range(start + 9*j, start + 9*j+9)
        graph.update(bits(i, k) for i, k in zip(cycle, cycle[1:]+cycle[:1]))
        if exception and j == 0:
            # Alternate enumeration in which old positions 0 and 1
            # name two independent contacts on the pentagon.
            cycle = [cycle[i] for i in (0, 2, 1, 3, 4)]
        for i, k, z in ((a, b, cycle[0]), (c, d, cycle[1])):
            graph.update((bits(root, i), bits(i, k), bits(k, z)))
            match[1 << i] = 1 << k
            w |= bits(i, k)
            arms.append((i, k, z))
        if exception and j == 0:
            match[1 << cycle[0]] = 1 << cycle[2]
            match[1 << cycle[1]] = 1 << cycle[3]
            t |= bits(b, d, cycle[2], cycle[3])
            s |= bits(a, c, cycle[0], cycle[1])
        else:
            match[1 << cycle[1]] = 1 << cycle[2]
            match[1 << cycle[3]] = 1 << cycle[4]
            t |= bits(b, d, cycle[2], cycle[4])
            s |= bits(a, c, cycle[1], cycle[3])
    v = bits(*range(start+9*m))
    assert not any(f & t == f for f in conflicts(v ^ edge, graph))
    assert not any(f & s == f for f in conflicts(v, graph - {edge}))
    assert not t & neighbours(1, graph) & neighbours(2, graph)
    old = bits(*range(12))
    old_bans = conflicts(old ^ edge, base)
    assert rank_function(conflicts(old, base))(old) == 6
    assert [z for z in subsets(old & ~(edge | bits(5, 8))) if z.bit_count() == 6
            and not any(f & z == f for f in old_bans)] == [2772]
    h, u, cols = t & s, t & ~s, sum(match)
    assert cols == s & ~(t | edge | bits(8))
    assert u & ~sum(match.values()) == bits(2, 7)
    bans = set(conflicts(v, graph))
    assert set(graph - base) - bans == (set(map(lambda ij: bits(*ij),
           [(7, 12), (0, 12), (1, 13), (13, 14), (1, 14)])) if switched else set())
    options = projection(bans, h, u, cols)
    assert all(len(row) == 1 for row in options)
    ambient = {row[0] for row in options}
    for deletion in (0, 1, 2, 3):
        extra = {f for f in set(conflicts(v ^ deletion, graph)) - bans if f & u and f & cols}
        reached = bits(2, 7)
        while True:
            old_reached = reached
            for pair in ambient | extra:
                if pair & reached:
                    reached |= match[pair & cols]
            if old_reached == reached:
                break
        assert bool(reached & w) == (not switched or deletion == 3)
        if not switched or deletion == 3:
            assert reached == u
    # Exhaust the boundary traces. Each is independent and survives W.
    exterior = conflicts(v ^ w, graph)
    boundary = bits(root, *(z for _, _, z in arms))
    count = 0
    blocked = set()
    failures = []
    for r in subsets(boundary):
        if any(f & r == f for f in exterior):
            continue
        count += 1
        available = []
        for i, k, z in arms:
            choices = [x for x in (i, k) if not any(f & (r | (1 << x)) == f for f in bans)]
            if choices:
                available.append(choices[0])
            else:
                blocked.add(i)
        combined = r | bits(*available)
        assert not any(f & combined == f for f in bans)
        if len(available) < m:
            failures.append(r)
    assert len(blocked) == 2*m
    if exception:
        assert failures and all(r & (1 << arms[0][2]) for r in failures)
    else:
        assert count == 2 * 3**m and not failures
    print(m, switched, count, len(failures))


def packing_checks():
    # Allowed value masks and edge tables include contradictory units,
    # predecessor implications, and additional exterior binary clauses.
    checked = 0
    for links in (((0, 1), (1, 2), (2, 3)), ((0, 1), (0, 2), (0, 3))):
        for tables in ((13, 13, 13), (6, 9, 6), (3, 12, 7), (0, 9, 0)):
            for domains in product(range(4), repeat=4):
                best, cores = 0, []
                for mask in reversed(list(subsets(15))):
                    ok = False
                    for assignment in subsets(mask):
                        vals = [(assignment >> i) & 1 for i in range(4)]
                        if not all(domains[i] >> vals[i] & 1 for i in range(4) if mask >> i & 1):
                            continue
                        if all(table >> (2*vals[i]+vals[j]) & 1
                               for (i, j), table in zip(links, tables)
                               if mask >> i & 1 and mask >> j & 1):
                            ok = True
                            break
                    if ok:
                        best = max(best, mask.bit_count())
                    elif not any(c & mask == c for c in cores):
                        cores.append(mask)
                packs = {0: 0}
                for c in cores:
                    for used, count in list(packs.items()):
                        if not used & c:
                            packs[used | c] = max(packs.get(used | c, 0), count+1)
                assert best == 4-max(packs.values())
                checked += 1
    print("Forest formulas", checked)



if __name__ == "__main__":
    packing_checks()
    for size, switch in product((1, 2, 3), (False, True)):
        family(size, switch)
    family(4, True, True)
