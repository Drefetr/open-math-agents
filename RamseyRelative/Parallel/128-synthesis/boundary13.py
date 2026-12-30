"""Replay the width-four seven-rank comparison. Python standard library, no data files."""
from functools import cache
from itertools import combinations

# McKay r38_27.g6.gz, line 318794 (one-based). Vertex numbering starts at 0.
FIRST = r"ZH?\G_ge?FWchOOEaCGQ@GBFWGE_?_ODOBD@PK?O?Ch`@_PGOPD@GAggIC?g"
# Same archive, record 41720.
SECOND = "ZHOXE_IHKc?J@HsC?@[GHo_agAA`?gCICWCg?s_gOOOsCCHPA@H?WSA_IDg?"
if not __debug__:
    raise RuntimeError("Assertions required")

CASES = [
    (0, FIRST, [(3,5),(8,10),(19,20),(1,26)], {0,15,24},
     [({15,24},{0}),({24},{15}),({15},{0}),({0},{24})]),
    (4, FIRST, [(6,2),(4,17),(25,18),(14,13)], {7,11,21},
     [({7},{11}),({7},{21}),({7,22},{11}),({21},{7})]),
    (6, SECOND, [(15,5),(2,17),(7,21),(19,13)], {8,10,16},
     [({10,20},{8}),({8},{16}),({8},{10}),({10},{8})])
]


def verify(mode, G6, ends, anchors, rows):
    assert ord(G6[0]) - 63 == 27
    bits = ''.join(format(ord(c)-63, '06b') for c in G6[1:])
    assert len(bits) == 354 and bits[-3:] == '000'
    N = [set() for _ in range(27)]
    for bit, (a,b) in zip(bits, ((a,b) for b in range(27) for a in range(b))):
        if bit == '1':
            N[a].add(b)
            N[b].add(a)

    def independent(U):
        return all(not N[u] & U for u in U)

    @cache
    def alpha(U):
        if not U:
            return 0
        v = max(U, key=lambda u: len(N[u] & U))
        rest = U - {v}
        return max(alpha(rest), 1 + alpha(rest - N[v]))

    V = frozenset(range(27))
    assert all(map(independent, N)) and alpha(V) == 7
    assert len(set(sum(ends, ()))) == 8 and len(anchors) == 3
    E = V - set(sum(ends, ()))
    assert anchors <= E and independent(anchors)
    for u,v in ends:
        assert N[u] - (E - anchors) == {v} and N[v] - (E - anchors) == {u}

    # A left letter stands for an endpoint row, a frozenset for the
    # corresponding left anchors. Store right rows literally.
    left, right = [], []
    edges = set()
    for i,(u,v) in enumerate(ends):
        L,D = N[u]&E, N[v]&E
        R,S = rows[i]
        assert R|S <= E-(L|D) and not R&S
        left.extend(['A','B',frozenset(S&anchors),frozenset(R&anchors),'A','B'])
        right.extend([R,S,L,D,L,D])
        edges.update((6*i+a,6*i+b) for a,b in [(0,1),(0,2),(0,5),(1,3),(1,4),(2,3),(4,5)])

    C = [(0,3),(1,2),(2,0),(3,1)]
    J = [(0,0),(0,4),(4,0),(4,4),(3,1),(1,3)]
    order = [1,2,3,0] if mode == 6 else range(4)
    for i,j in combinations(order,2):
        pairs = C
        if mode == 4 and (i,j) == (0,3):
            pairs = J
        if mode == 6:
            if (i,j) == (1,0):
                pairs = J
            if (i,j) == (3,0):
                pairs = [(b,a^1) for a,b in J]
            if (i,j) == (1,3):
                pairs = C[1:]
        edges.update(tuple(sorted((6*i+a,6*j+b))) for a,b in pairs)

    sites = range(24)
    # Integer labels 2*i and 2*i+1 represent left endpoints.
    end_edges = {(2*i,2*i+1) for i in range(4)}
    if mode == 4:
        end_edges.add((0,6))
    if mode == 6:
        end_edges.update([(0,2),(1,6)])
    def endpoint(i):
        return 2*(i//6) + (i%2) if isinstance(left[i],str) else None

    for a,b in combinations(sites,2):
        if endpoint(a) is None or endpoint(b) is None:
            continue
        if tuple(sorted((endpoint(a),endpoint(b)))) in end_edges:
            assert (a,b) in edges
    assert all(independent(row) and row <= E for row in right)
    assert all(not (left[i]&right[i]) for i in sites if not isinstance(left[i],str))
    for a,b in edges:
        assert not right[a]&right[b]
        x,y = left[a],left[b]
        if isinstance(x,str) and isinstance(y,str):
            assert tuple(sorted((endpoint(a),endpoint(b)))) in end_edges
        elif not isinstance(x,str) and not isinstance(y,str):
            assert not x&y
    assert all(not set(combinations(triple,2)) <= edges for triple in combinations(sites,3))


    def selections(A):
        if not A:
            yield frozenset()
            return
        a = min(A)
        rest = A-{a}
        yield from selections(rest)
        for I in selections(rest-{b for u,b in edges if u == a}):
            yield I|{a}

    count = 0
    for I in selections(set(sites)):
        count += 1
        credit = len({i//6 for i in I if isinstance(left[i],str)})
        blocked = set().union(*(right[i] for i in I))
        # Refilling can restore a blocked anchor unless its mate is blocked.
        mates = set().union(*(left[i] for i in I if not isinstance(left[i],str)))
        blocked -= anchors - mates
        assert len(I) + alpha(E-blocked) <= 7 + credit, (I,blocked)
    print(f"Path {mode}, {sum(map(len,N))//2} right edges, {count} site masks, gain {27-16+24+3}")


for case in CASES:
    verify(*case)
