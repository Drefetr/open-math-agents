"""Direct checks of block width and shared-bare-contact recovery."""
from itertools import product
from random import Random
from contact_tables import edge, add, subs
from heavy_wiring import graph
from joint_parts import cap
from return_joins import induced


def orders():
    rng = Random(151)
    tested = 0
    for _ in range(120):
        n = rng.randrange(2, 7)
        blocks = [rng.randrange(n) for _ in range(n)]
        Q = set(blocks)
        rel = {(a, b) for a in Q for b in Q if a < b and rng.random() < .4}
        for c in sorted(Q):
            rel |= {(a, b) for a in Q for b in Q if (a, c) in rel and (c, b) in rel}
        arcs = {(i, j) for i in range(n) for j in range(n)
                if i != j and (blocks[i] == blocks[j] or (blocks[i], blocks[j]) in rel)}
        chains = [S for S in subs(Q) if not any(a in S and b in S for a, b in rel)]
        for I in subs(range(n)):
            single = {q for q in Q if sum(blocks[i] == q for i in I) == 1}
            width = max(len(S & single) for S in chains)
            # Choose zeros, then take all compatible ones.
            direct = max(len(Z)+len(I-{j for i, j in arcs if i in Z}) for Z in subs(I))
            assert direct == len(I)+width
            tested += 1
        for S in chains:
            if any(blocks.count(q) != 1 for q in S):
                continue
            strict = {b for a, b in rel if a in S}
            zeros = {i for i in range(n) if blocks[i] in S | strict}
            ones = {i for i in range(n) if blocks[i] not in strict}
            assert zeros | ones == set(range(n))
            assert {blocks[i] for i in zeros & ones} == S
            assert not arcs.intersection(product(zeros, ones))
    return tested


def physical(r):
    h, a, c, b, t = range(5)
    g = graph(5, [(h, a), (a, c), (h, c), (h, b), (b, t)])
    rows, options = {}, []
    for _ in range(r):
        i, x, y, z = [add(g) for _ in range(4)]
        rows[i] = {x, y, b}
        options.append(z)
        for v in rows[i]:
            edge(g, i, v)
        edge(g, x, z)
    for j in range(1, r):
        left, right = add(g), add(g)
        edge(g, left, right)
        edge(g, left, options[j-1])
        for z in options[j:]:
            edge(g, right, z)
    C = 3*r+2
    assert cap(g) == C
    for i in rows:
        # With h and i selected the other two triangle points conflict.
        rem = induced(g, set(g)-{h, i}-rows[i])
        assert cap(rem) == C-2
    out = induced(g, set(g)-{h}-set(rows))
    for j, row in enumerate(rows.values()):
        for side in range(2):
            v = len(g)+2*j+side
            out[v] = set()
            for w in row | ({c} if not side else set()):
                edge(out, v, w)
    assert len(out)-len(g) == r-1 and cap(out) == C
    return len(g), len(out), C


if __name__ == "__main__":
    print("block/trace comparisons", orders())
    print("physical orders and caps", [physical(r) for r in (2, 3, 4)])
