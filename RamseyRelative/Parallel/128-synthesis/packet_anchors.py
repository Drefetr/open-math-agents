"""Small checks for PacketAnchors. Standard library only."""
from itertools import product
from random import Random
from record_splits import e, pairs, conflicts, rank, safe, subsets
from recalled_packets import packet

rng = Random(151)


def template(a):
    if a == 1:
        return {0, 1}, {e(0, 1)}, [0]
    assert a == 2
    return set(range(5)), {e(i, (i+1) % 5) for i in range(5)}, [0, 2]


def install(v, g, p, a, thin=False):
    q, edges, anchors = template(a)
    ext = v-p
    sites = q-set(anchors)
    w = ext | {("site", z) for z in sites}
    f = {edge for edge in g if edge <= ext}
    for edge in edges:
        if edge <= sites:
            f.add(frozenset(("site", z) for z in edge))
    for x in p:
        for u in anchors:
            point = (x, u)
            w.add(point)
            row = {y for y in ext if e(x, y) in g}
            if thin and row:
                row.remove(min(row))
            f.update(e(point, y) for y in row)
            f.update(e(point, ("site", z)) for z in sites if e(u, z) in edges)
    return w, f


def trials():
    tested = marked = ties = mixed = 0
    for _ in range(400):
        v = set(range(8))
        g = set()
        for edge in pairs(sorted(v)):
            x, y = edge
            common = {z for z in v-edge if e(x, z) in g and e(y, z) in g}
            if rng.random() < .48 and safe(common, g):
                g.add(edge)
        original = conflicts(v, g)
        c = rank(v, original)
        p = rng.choice([s for s in subsets(v) if 1 <= len(s) <= 3 and safe(s, g)])
        r = {x for x in v-p if rng.random() < .4}
        host = v-r
        bad = conflicts(host, g)
        d = c-rank(host-p, bad)
        for a in range(1, min(2, d)+1):
            t = d-a
            for thin in [False, True]:
                if any(len(s & p) >= 2 and safe(s, bad) and
                       len(s)+t+(a-1+int(thin))*len(s & p) > c
                       for s in subsets(host)):
                    continue
                w, f = install(host, g, p, a, thin)
                assert len(w) == len(host)+(a-1)*len(p)+(1 if a == 1 else 3)
                assert rank(w, conflicts(w, f)) <= c-t
                tested += 1
                marked += any(len(z) == 3 for z in bad)
                mixed += t > 0
                if (thin and a == 1 and not t and len(r) == 1 and
                        all(sum(x in edge for edge in g) >= 2 for x in v)):
                    assert len(f) < len(g)
                    old = sum(edge not in original for edge in g)
                    updated = conflicts(w, f)
                    assert sum(edge not in updated for edge in f) <= old
                    ties += 1
    assert ties and marked and mixed
    print("installations, marked hosts, mixed targets, edge ties tested:",
          tested, marked, mixed, ties)


def paths():
    h = 2
    v, g, _ = template(h)
    g.remove(e(0, 1))
    packet_set = {0, 1}
    core = v-packet_set
    left, right = set(), set()
    for i in range(2*h):
        a, b = 5+2*i, 6+2*i
        left.add(a)
        right.add(b)
        g.update([e(0, a), e(a, b), e(b, 1)])
    v = v | left | right
    assert conflicts(v, g) == g and rank(v, g) == 3*h
    w, f = install(v-core, g, packet_set, h)
    assert len(w)-len(v) == h and rank(w, conflicts(w, f)) == 3*h
    # For each exterior deletion optimize both copy counts exactly.
    # Single-label and joint-label tests cover all positive multiplicities.
    count = 0
    for d in subsets(v-packet_set):
        rest = v-packet_set-d
        def room(chosen):
            available = {z for z in rest if all(e(i, z) not in g for i in chosen)}
            return 3*h-rank(available, g)
        a, b, joint = room({0}), room({1}), room(packet_set)
        optimum = max(a, b, min(a+b, joint))
        assert optimum <= len(d)+2
        count += 1
    print("all exterior deletions checked:", count)


def prefixes():
    cases = 0
    for m, b in [(3, 3), (4, 5)]:
        q = 2*b
        p0 = 2*m*(q+1)
        for w in product(range(b+1), repeat=m):
            got = max(packet(m, q, w).values())
            assert got == p0+max(w)
            cases += 1
    print("simultaneous per-packet multiplicity checks:", cases)


if __name__ == "__main__":
    trials()
    paths()
    prefixes()
