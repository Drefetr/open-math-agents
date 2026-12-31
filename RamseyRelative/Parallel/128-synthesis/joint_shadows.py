"""Light finite checks for JointShadows.md. No search over extremizers."""
from itertools import combinations
from cut_rewiring import edge, powers


def pairs(label):
    return {edge(i, j) for i, j in combinations(label, 2)}


def windmill():
    alphabet = set(range(8))
    labels = dict(enumerate(map(frozenset, combinations(alphabet, 3)), 57))
    x = 56
    old = set(range(x))
    symbol = dict(enumerate(v for pair in combinations(alphabet, 2) for v in pair))
    petals = {edge(i, i+1) for i in range(0, x, 2)}
    assert {frozenset(symbol[v] for v in pair) for pair in petals} == pairs(alphabet)
    rows = {v: {w for w in old if symbol[w] in label}
            for v, label in labels.items()}
    template = {edge(i, j) for i, j in combinations(labels, 2)
                if not labels[i] & labels[j]}
    for i, j in template:
        assert not rows[i] & rows[j]
    rows[x] = old
    graph = template | petals | {edge(i, j) for i, row in rows.items() for j in row}
    adj = {i: set() for i in range(113)}
    for i, j in graph:
        adj[i].add(j)
        adj[j].add(i)
    # Check every actual triangle, bare edge and possible four-clique.
    bare = set()
    triangles = set()
    for i, j in graph:
        tips = adj[i] & adj[j]
        if not tips:
            bare.add(edge(i, j))
        assert all(not (adj[t] & tips) for t in tips)
        triangles.update(frozenset((i, j, t)) for t in tips)
    assert bare == template | {edge(v, u) for v, row in rows.items()
                               for u in row if (u ^ 1) not in row}
    assert triangles == {p | {v} for v, row in rows.items() for p in petals if p <= row}

    # Six times a left inverse on EVERY independent subfamily at once.
    # Only entries indexed by disjoint triples may be nonzero off-diagonal.
    for i, a in labels.items():
        for j, b in labels.items():
            value = sum(6*int(pair <= a)-3*len(pair & a)+2 for pair in pairs(b))
            assert value == (6 if i == j or edge(i, j) in template else 0)
    # For any independent family the pair incidence columns are independent.
    # Thus at least one different petal per site must lose a leaf. With x
    # present all petals lose a leaf, so use the following check:
    # each intersecting family has at most 21 members by the cyclic interval
    # test (average its intersection with a random relabelling).
    intervals = [frozenset((i+j) % 8 for j in range(3)) for i in range(8)]
    assert max(len(s) for s in powers(intervals)
               if all(a & b for a, b in combinations(s, 2))) == 3
    assert 3*len(labels)//8 == sum(0 in a for a in labels.values()) == 21
    assert 1+len(petals)+21 <= len(old)
    assert not any(t <= old for t in bare | triangles)
    deficit = len(old)-(1+len(petals))
    assert len(labels) > 2*deficit
    print("Old cap, centre deficit, new sites:", len(old), deficit, len(labels))


def mixed():
    # Three real pairs and three padded singletons, one of each type per
    # unordered symbol pair. Each surviving covered item needs a real loss.
    blocks = [{0, 1}, {2, 3}, {4, 5}, {6}, {7}, {8}]
    assigned = [0, 1, 0, 2, 1, 2, 0, 0, 1]
    padded = [edge(0, 1), edge(0, 2), edge(1, 2)]*2
    for family in powers(pairs(range(3))):
        shadow = set().union(*(pairs(label) for label in family))
        for losses in powers(range(9)):
            if any(not (b & losses) and any({assigned[i] for i in b} <= label
                                            for label in family) for b in blocks):
                continue
            assert len(losses) >= sum(t in shadow for t in padded)


def packing():
    # Check the deterministic clean-up and its accounting on a small
    # graph with overlapping triangles and edges outside the packing.
    V = range(8)
    original = {edge(i, j) for i, j in combinations(V, 2) if (i+j) % 3}
    remaining = original.copy()
    chosen = []
    for triple in combinations(V, 3):
        block = pairs(triple)
        if block <= remaining:
            chosen.append(block)
            remaining -= block
    assert chosen and remaining
    assert not any(pairs(t) <= remaining for t in combinations(V, 3))
    for S in powers(V):
        internal = pairs(S)
        hits = sum(bool(t & internal) for t in chosen)
        assert len(internal & (original-remaining)) <= 3*hits


if __name__ == "__main__":
    windmill()
    mixed()
    packing()
    print("Actual conflicts, simultaneous shadow ranks, padding and removal passed.")
