"""Replay the seven-rank comparison. Python standard library, no data files."""
from functools import cache
from itertools import combinations

# McKay r38_27.g6.gz, line 318794 (one-based). Vertex numbering starts at 0.
G6 = r"ZH?\G_ge?FWchOOEaCGQ@GBFWGE_?_ODOBD@PK?O?Ch`@_PGOPD@GAggIC?g"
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
ends = [(0,6),(1,13)]
anchors = {3,8,15,19,23}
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
    R,S = [({8,19,22},{3,16}),({3},{8,19})][i]
    assert not R&S and R|S <= E-(L|D)
    for j,W in enumerate((R,S)):
        c,d = ends[1-i][::1 if i == j else -1]
        assert independent(W) and not W&N[d]
        assert alpha((E-L-D-W)|{c}) == 5
    left.extend(['A','B',frozenset(S&anchors),frozenset(R&anchors),'A','B'])
    right.extend([R,S,L,D,L,D])
    edges.update((6*i+a,6*i+b) for a,b in [(0,1),(0,2),(0,5),(1,3),(1,4),(2,3),(4,5)])
edges.update([(0,9),(1,8),(2,6),(3,7)])
sites = range(12)
assert all(independent(row) and row <= E for row in right)
assert all(not (left[i]&right[i]) for i in sites if not isinstance(left[i],str))
for a,b in edges:
    assert not right[a]&right[b]
    x,y = left[a],left[b]
    if isinstance(x,str) and isinstance(y,str):
        assert a//6 == b//6 and x != y
    elif not isinstance(x,str) and not isinstance(y,str):
        assert not x&y
assert all(not set(combinations(triple,2)) <= edges for triple in combinations(sites,3))

count = 0
for mask in range(1<<12):
    I = {i for i in sites if mask >> i & 1}
    if any(a in I and b in I for a,b in edges):
        continue
    count += 1
    credit = len({i//6 for i in I if isinstance(left[i],str)})
    blocked = set().union(*(right[i] for i in I))
    # Refilling can restore a blocked anchor unless its mate is blocked.
    mates = set().union(*(left[i] for i in I if not isinstance(left[i],str)))
    blocked -= anchors - mates
    assert len(I) + alpha(E-blocked) <= 7 + credit, (I,blocked)
print(f"27 vertices, {sum(map(len,N))//2} edges, alpha 7, four row caps 5")
print(f"{count} independent site masks verified, gain {27-8+12+5}")
