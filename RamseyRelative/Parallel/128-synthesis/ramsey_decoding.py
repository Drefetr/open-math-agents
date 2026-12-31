"""Small exact fixtures for RamseyDecoding.md. Run with assertions enabled."""
from itertools import combinations, product
from cut_rewiring import edge, powers, conflicts


def parity(e, p):
    return len(e & p) % 2


def cycles(v, f):
    out = set()
    def visit(path, used):
        for y in v:
            e = edge(path[-1], y)
            if e not in f:
                continue
            if y == path[0] and len(path) >= 3:
                out.add(frozenset(used | {e}))
            elif y not in path:
                visit(path+[y], used | {e})
    for x in v:
        visit([x], set())
    return out


def vertices(es):
    return frozenset().union(*es)


def balanced(x, cs, p):
    return not any(vertices(z) <= x and parity(z, p) for z in cs)


def check_lift(v, f, single=None):
    cs = cycles(v, f)
    positions = {(i, b) for i in v for b in (0, 1) if i != single or not b}
    count = 0
    for p in powers(f):
        h = {edge((i,b), (j,c)) for (i,b),(j,c) in combinations(positions, 2)
             if i == j or (edge(i,j) in f and (b ^ c) != int(edge(i,j) in p))}
        assert (not any(len(q) == 3 for q in conflicts(positions, h))) == (
            not any(len(z) == 3 and parity(z, p) for z in cs))
        projections = {frozenset(i for i, b in s) for s in powers(positions)
                       if not any(e <= s for e in h)}
        assert projections == {x for x in powers(v) if balanced(x, cs, p)}
        count += 1
    return count


def paths(v, f, a, b):
    def visit(end, seen, es):
        if end == b:
            yield seen, es
            return
        for x in v-seen:
            if edge(x, end) in f and sum(edge(x,y) in f for y in seen) == 1:
                yield from visit(x, seen | {x}, es | {edge(x, end)})
    yield from visit(a, {a}, set())


def port_certificate(v, f, p, g, r, single=None):
    """Exact exponential path test. Edges are frozensets, p is the 1-edge set.

    v holds class labels, f is on labels, g is on (label,bit) positions.
    Return a dict of support/forbidden-set records to avoided positions,
    or None if there is no certificate for this particular labelled graph.
    """
    positions = {(i,b) for i in v for b in (0,1) if i != single or b == 0}
    if None in v or (single is not None and single not in v) or not p <= f or any(len(e) != 2 or not e <= v for e in f):
        raise ValueError("invalid class graph")
    if any(len(e) != 2 or not e <= positions for e in g):
        raise ValueError("invalid original graph")
    cs = cycles(v, f)
    if any(len(z) == 3 and parity(z, p) for z in cs):
        raise ValueError("comparison graph has a triangle")
    def excluded(a, b):
        i, x = a
        j, y = b
        return i == j or (edge(i,j) in f and (x ^ y) != int(edge(i,j) in p))
    records = [q for q in conflicts(positions, g)
               if not any(excluded(a,b) for a,b in combinations(q, 2))]
    if single is not None:
        records.append(frozenset({(single, 1)}))
    supports = {q: {i for i,_ in q} for q in records}
    def compatible(q, a, h, b):
        for w, es in paths(v, f, a[0], b[0]):
            u = w | supports[q] | supports[h]
            if len(u) <= r and balanced(u, cs, p) and parity(es, p) != a[1] ^ b[1]:
                return False
        return True
    def visit(chosen):
        if len(chosen) == len(records):
            return chosen
        q = records[len(chosen)]
        for a in q:
            if all(compatible(q,a,h,b) for h,b in chosen.items()):
                result = visit({**chosen, q: a})
                if result is not None:
                    return result
        return None
    return visit({})


def decode(x, f, p, certificate):
    """Propagate the certificate on a supplied balanced class selection."""
    bits = {}
    seeds = [(i,1-b) for q,(i,b) in certificate.items() if all(j in x for j,_ in q)]
    for i, start in seeds + [(j,0) for j in x]:
        if i in bits:
            continue
        todo = [(i,start)]
        while todo:
            u,b = todo.pop()
            if u in bits:
                if bits[u] != b:
                    raise ValueError("unbalanced selection")
                continue
            bits[u] = b
            for w in x:
                if edge(u,w) in f:
                    todo.append((w,b ^ int(edge(u,w) in p)))
    if any(bits[i] != b for i,b in seeds):
        raise ValueError("incompatible requests")
    return frozenset(bits.items())


def conditional():
    v = set(range(5))
    f = {edge(i, (i+1) % 5) for i in v}
    cs = cycles(v, f)
    records = [{(0,0),(1,1)}, {(0,1),(2,0)}, {(1,0),(4,1)}]
    g = {frozenset(t) for t in records}
    positions = set(product(v, (0,1)))
    assert conflicts(positions, g) == g
    for t in records:
        assert all(edge(i,j) not in f or b != c for (i,b),(j,c) in combinations(t,2))
    certificate = port_certificate(v, f, f, g, 5)
    assert certificate is not None
    for x in powers(v):
        if balanced(x, cs, f):
            row = decode(x, f, f, certificate)
            assert len(row) == len(x) and not any(e <= row for e in g)
    odd = port_certificate(v, f, f, set(), 5, single=2)
    assert (2,0) in decode({1,2,3}, f, f, odd)
    assert port_certificate({0,1}, set(), set(),
                            {edge((0,b),(1,c)) for b,c in product((0,1), repeat=2)}, 2) is None
    passing = []
    for active in (False, True):
        winners = []
        for ports in product(*records):
            supports = [{x for x,_ in t} if active else {i}
                        for t,(i,b) in zip(records, ports)]
            rule = all(not balanced(w | supports[i] | supports[j], cs, f)
                       or parity(es, f) == (ports[i][1] ^ ports[j][1])
                       for i,j in combinations(range(len(ports)),2)
                       for w, es in paths(v, f, ports[i][0], ports[j][0]))
            direct = True
            for x in powers(v):
                if not balanced(x, cs, f):
                    continue
                choices = [dict(zip(x, bits)) for bits in product((0,1), repeat=len(x))]
                direct &= any(all(bits[i] != bits[j] for i,j in f if {i,j} <= x)
                              and all(bits[i] != b for (i,b), s in zip(ports, supports)
                                      if s <= x) for bits in choices)
            assert direct == rule
            if rule:
                winners.append(ports)
        passing.append(winners)
    assert not passing[0] and ((0,0),(2,0),(4,1)) in passing[1]


def relation(v, f, bad):
    cs = cycles(v, f)
    tris = [z for z in cs if len(z) == 3]
    span = {frozenset()}
    for z in tris:
        span |= {x ^ z for x in span}
    def consistent(chosen):
        for k in range(1, len(chosen)+1, 2):
            for sub in combinations(chosen, k):
                total = frozenset()
                for z in sub:
                    total ^= z
                if total in span:
                    return False
        return True
    menus = [[z for z in cs if vertices(z) <= b] for b in bad]
    primal = any(all(not parity(z, p) for z in tris) and
                 all(not balanced(b, cs, p) for b in bad) for p in powers(f))
    assert primal == any(consistent(zs) for zs in product(*menus))
    return primal


def marked_example():
    # Three pentagonal prisms, one port each, D a triangle.
    v = set(range(15))
    p = {edge(5*k+i, 5*k+(i+1)%5) for k in range(3) for i in range(5)}
    h = {edge((i,0),(i,1)) for i in v}
    h |= {edge((i,b),(j,b)) for i,j in p for b in (0,1)}
    ports = {(0,0),(5,0),(10,0)}
    g = h | {edge(i,j) for i,j in combinations(ports,2)}
    bans = conflicts(set(product(v,(0,1))), g)
    assert bans == h | {frozenset(ports)}
    cert = port_certificate(v, p, p, g, 12)
    assert cert is not None
    count = 0
    for omitted in product(range(5), repeat=3):
        x = v-{5*i+j for i,j in enumerate(omitted)}
        row = decode(x, p, p, cert)
        assert len(row) == 12 and not any(q <= row for q in bans)
        count += 1
    print("maximum projected selections in marked example:", count)


if __name__ == "__main__":
    marked_example()
    v = set(range(5))
    rim = {edge(i, (i+1) % 5) for i in v}
    print("lift labellings:", check_lift(v, rim), check_lift(v, rim | {edge(0,2)}, 0))
    conditional()
    # Three squares of K(2,3) sum to zero. Each alone can be unbalanced.
    f = {edge(i,j) for i in (0,1) for j in (2,3,4)}
    bad = [v-{j} for j in (2,3,4)]
    assert not relation(v, f, bad)
    assert all(relation(v, f, two) for two in combinations(bad, 2))
    square = {edge(i, (i+1) % 4) for i in range(4)}
    assert not relation(v, square | {edge(4,i) for i in range(4)}, [v-{4}])
    print("conditional choices, odd dependency and external triangle span passed")
