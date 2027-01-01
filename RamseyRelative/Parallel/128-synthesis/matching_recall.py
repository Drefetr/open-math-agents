"""Small checks for MatchingRecall. Standard library, no Ramsey table."""
from itertools import product
from random import Random
from record_splits import conflicts, e, safe, subsets, pairs, rank
from recalled_packets import packet

rng = Random(151)
rows = [tuple((i & j).bit_count() % 2 for j in range(1, 5)) for i in range(8)]
r = len(rows)


def kept(B, bits):
    masks = [{i for i, bit in enumerate(bits) if rows[j][i] == bit} for j in B]
    for cols in reversed(subsets(range(len(bits)))):
        if all(any(x <= a for a in masks) for x in pairs(cols)) and all(
                any(i in a for a in masks) for i in cols):
            return cols
    raise AssertionError


def matrix():
    count = 0
    for B in subsets(range(r)):
        for bits in product(range(2), repeat=4):
            assert 4-len(kept(B, bits)) <= r-len(B)+(len(B) == 1)
            count += 1
    # The argument needs both singleton and pair agreement.
    for j in range(r):
        assert not kept({j}, tuple(1-x for x in rows[j]))
    return count


def joint():
    # Five lost pairs, last one protected at its zeroth endpoint only.
    # Also include supported cross-pairs with tips outside the labels.
    gates = [((i, 0), (i, 1)) for i in range(5)]
    links = {e(*gate) for gate in gates}
    ext = set().union(*links)
    for i, (u, v) in enumerate(zip(gates, gates[1:])):
        w = ('tip', i)
        ext.add(w)
        links.update((e(u[1], v[0]), e(u[1], w), e(v[0], w)))
    labels = {0, 1, 2}
    ends = set().union(*gates)
    original = conflicts(ext | labels, links | {e(x, y) for x in labels for y in ends})
    copies = {(x, i, 'copy') for x in labels for i in range(r)}
    out = links.copy()
    for v in copies:
        out.update(e(v, gate[bit]) for gate, bit in zip(gates, rows[v[1]]+(0,)))
    final = conflicts(ext | copies, out)
    assert all(e(*gate) in final-original for gate in gates)
    feasible = corrections = 0
    for _ in range(1500):
        bits = tuple(rng.randrange(2) for _ in gates)
        U = {gate[b] for gate, b in zip(gates, bits) if rng.random() < .8}
        L = set(range(rng.randint(2, 3)))
        choices = {x: {i for i in range(r) if rng.random() < .5 and
                        safe(U | {(x, i, 'copy')}, final)} for x in L}
        if not all(choices.values()):
            continue
        selected = {(x, i, 'copy') for x in L for i in choices[x]}
        assert safe(U | selected, final)
        B = set.intersection(*choices.values())
        u = len(set.union(*choices.values()))
        assert r-len(B) <= r*len(L)-len(selected)-(r-u)
        good = kept(B, bits[:4])
        fixed = {v for v in U if v[0] in good}
        assert len(U-fixed) <= r-len(B)+2
        assert safe(fixed | L, original)
        feasible += 1
        corrections += not safe(U | L, original)
    assert feasible and corrections
    return feasible, corrections


def gain():
    # Path optima, gate optima and the anchor choices separate here.
    # Enumerate the active label traces per anchor, then combine by union.
    d, m = r+1, 3
    sizes = [m]+[2]*3+[3]*5
    assert len(sizes) == d and sum(sizes) == r*m
    base = sum(4*d*z for z in sizes)
    assert all(max(packet(z, 2*d-1, [1]*z).values()) == 4*d*z+1 for z in set(sizes))
    old = base+2*d
    paths = packet(m, 2*d-1, [0]*m)
    dp = {frozenset(): 0}
    for _ in rows:
        nxt = {}
        for s, value in dp.items():
            for chosen in subsets(range(m)):
                nxt[s | chosen] = max(nxt.get(s | chosen, 0), value+max(1, len(chosen)))
        dp = nxt
    new = base-4*d*m+d+max(paths[s]+v for s, v in dp.items())
    assert new == old-1
    return r*m+r-sum(sizes)


if __name__ == "__main__":
    print("Shorter matrix prescriptions:", matrix())
    print("Simultaneous traces and necessary corrections:", joint())
    print("Gain at one rank drop:", gain())
