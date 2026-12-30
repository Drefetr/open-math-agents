"""Local checks for WidthReturns.md. Run with assertions enabled."""
from itertools import combinations, product
from random import Random
from boundary_gain import conflicts, points, subsets, rank_function
from joint_precolouring import base, bits, edge, neighbours, projection


def certificate_checks():
    # A clause is the set of literals it permits, indexed 2i, 2i+1.
    rng = Random(151)
    checked = 0
    for n in range(1, 7):
        choices = [bits(*(2*i + val for i, val in enumerate(row)))
                   for row in product((0, 1), repeat=n)]
        all_rows = (1 << len(choices)) - 1
        clauses = [bits(i) for i in range(2*n)] + [
            bits(i, j) for i, j in combinations(range(2*n), 2) if i//2 != j//2]
        admits = {c: sum(1 << i for i, row in enumerate(choices) if c & row) for c in clauses}
        for _ in range(150):
            rng.shuffle(clauses)
            minimal = clauses.copy()
            for c in clauses:
                ok = all_rows
                for d in minimal:
                    if d != c:
                        ok &= admits[d]
                if not ok:
                    minimal.remove(c)
            variables = {i//2 for c in minimal for i in range(2*n) if c & (1 << i)}
            assert len(minimal) <= 2*len(variables)
            assert sum(c.bit_count() == 1 for c in minimal) <= 2
            checked += 1
    return checked


def packing(family):
    packs = {0: 0}
    for item in family:
        for mask, count in list(packs.items()):
            if not mask & item:
                packs[mask | item] = max(packs.get(mask | item, 0), count+1)
    return max(packs.values())


def mixed_checks():
    # Three variables, three external labels. Each pair below gives the
    # forbidden assignment and the selected labels that activate it.
    rng = Random(151)
    checked = 0
    for _ in range(300):
        clauses = []
        for i in range(3):
            for a in range(2):
                if rng.randrange(2):
                    clauses.append((bits(i), a << i, rng.choice([1, 2, 4, 3, 5, 6])))
        for i, j in combinations(range(3), 2):
            for a, b in product((0, 1), repeat=2):
                if rng.randrange(2):
                    clauses.append((bits(i, j), (a << i) | (b << j), rng.choice([1, 2, 4])))
        cores, varcores = [], []
        best = 0
        for mask in reversed(list(subsets(63))):
            v, r = mask & 7, mask >> 3
            ok = any(all((p & v) != p or (t & r) != t or (row & p) != value
                         for p, value, t in clauses) for row in subsets(v))
            if ok:
                best = max(best, mask.bit_count())
            else:
                if not any(c & mask == c for c in cores):
                    cores.append(mask)
                if r == 7 and not any(c & v == c for c in varcores):
                    varcores.append(v)
        q = 6 - best
        assert q == min(z.bit_count() for z in subsets(63) if all(c & z for c in cores))
        # Base is edgeless. Greedily strip disjoint labelled triangles.
        used = 0
        for p, _, t in clauses:
            triple = p | (t << 3)
            if p.bit_count() == 2 and not used & triple:
                used |= triple
        single = [c for c in varcores if c.bit_count() == 1 and not c & used]
        assert q <= used.bit_count() + len(single)
        # For every endpoint projection a vertex cover of its incidence
        # graph kills all binary clauses after discarding its variables/tips.
        triples = sorted({(p, t) for p, _, t in clauses if p.bit_count() == 2})
        for chosen in product(*(list(points(p)) for p, t in triples)):
            inc = [i | (t << 3) for i, (_, t) in zip(chosen, triples)]
            assert q <= packing(inc) + packing(varcores)
            checked += 1
    return checked


def fan(h):
    # Module, then h+h arms (s,t,v,u) and a common tip 2.
    graph = set(base)
    t, s = 2772, 2899
    left, right, region, columns = 0, 0, 0, 0
    for j in range(2*h):
        a, d, p, u = range(12+4*j, 16+4*j)
        graph.update(bits(i, k) for i, k in ((7,a), (a,d), (d,p), (p,u), (2,p)))
        s |= bits(a,p)
        t |= bits(d,u)
        columns |= bits(a,p)
        region |= bits(p,u)
        if j < h:
            left |= bits(p)
        else:
            right |= bits(p)
    graph.update(i | k for i in points(left) for k in points(right))
    v = bits(*range(12+8*h))
    bans = set(conflicts(v, graph))
    assert not any(f & t == f for f in conflicts(v ^ edge, graph))
    assert not any(f & s == f for f in conflicts(v, graph - {edge}))
    assert not t & neighbours(1, graph) & neighbours(2, graph)
    assert rank_function(conflicts(4095, base))(4095) == 6
    options = projection(bans, s & t, t & ~s, columns)
    assert all(all(pair & region != pair or pair in bans for pair in row) for row in options)
    for i in points(left | right):
        assert sum(1 for p in points(region) if (i | p) in bans) == 1
    assert {f & region for f in bans if f & bits(2) and f & region} == {
        i | k for i in points(left) for k in points(right)}
    return h*h


if __name__ == "__main__":
    print("Minimal contradictions", certificate_checks())
    print("Contact projections", mixed_checks())
    print("Fan edges", [fan(h) for h in (1, 2, 4)])
