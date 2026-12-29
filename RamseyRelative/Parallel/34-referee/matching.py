"""Prescribed graph only. Scaled pools, no sampling, no claim about the full cap."""
from collections import Counter, defaultdict
from itertools import combinations, product

n, f, d = 1200, 490, 54
r, b = n - f - d + 11, 2*n + 33
bits = range(2)
root, p = ('root',), ('p',)
links = [('L', i) for i in range(4)]  # adjacent indices on one shore
boundary = set(links) | {root, p}
adj = defaultdict(dict)  # -1 is bare


def check(ok):
    if not ok:
        raise ValueError('failed matching control')


def edge(x, y, sign=-1):
    check(x != y and y not in adj[x])
    adj[x][y] = adj[y][x] = sign


def pair(tag, *indices):
    return [(tag, *indices, i) for i in bits]


def core(a):
    """Shore a. Keep the slots for the later exhaustive guard test."""
    h = lambda s, i, j: ('h', a, s, i, j)
    own, other = links[2*a:2*a+2], links[2-2*a:4-2*a]
    slots, guards = [], set()
    for i, j in product(bits, range(4)):
        slots.append([h(0, i, j), h(1, 1-i, 1-j if j < 2 else j)])
        edge(*slots[-1])
        for s in bits:
            edge(h(s, i, j), own[i], s)
            if j < 2:
                edge(h(s, i, j), other[j], i ^ j)
                if i == 0:
                    edge(h(s, 0, j), h(s, 1, j), 1-s)
        for k in range(4):
            if max(j, k) < 2:
                continue
            g = ('g', a, i, j, k)
            guards.add(g)
            edge(g, own[1-i])
            edge(h(0, i, j), h(1, i, k), 0)
            edge(g, h(0, i, j), 1)
            edge(g, h(1, i, k), 0)
    return slots, guards


def private(i, s):
    old = sorted(v for v, t in adj[links[i]].items() if t == 1-s and v[0] == 'h')
    check(len(old) == 6)
    helpers = {}
    pool = D[i, s]
    for j, x in enumerate(D[i, 1-s]):
        helpers[x] = [pool[9*(j//9) + (j+k)%9] for k in range(1, 5)]
    for j, x in enumerate(old):
        helpers[x] = pool[9*j:9*j+4]
    check(max(Counter(y for ys in helpers.values() for y in ys).values()) == 5)
    h = [pair('H', i, s, j) for j in range(r)]
    pairs = iter(h)
    for x, ys in helpers.items():
        check(len(set(ys)) == 4)
        for y in ys:
            edge(x, y, s)
        for j in (0, 2):
            zs = next(pairs)
            edge(*zs, s)
            for z, y in zip(zs, ys[j:j+2]):
                edge(z, x, 1-s)
                edge(z, y, 1-s)
            for _ in bits:
                g = next(guards[i])
                for z in zs:
                    edge(g, z, 1-s)
    penalties = 0
    for x, y in combinations(helpers, 2):
        if set(helpers[x]).intersection(helpers[y]):
            u, v = next(pairs)
            edge(u, v)
            edge(u, x)
            edge(v, y)
            penalties += 1
    check(penalties <= 10*d)
    for u, v in pairs:
        edge(u, v)
    return h, penalties


edge(root, p)
for i, x in enumerate(links):
    edge(root, x, i//2)
for i, j in product(bits, repeat=2):
    edge(links[i], links[2+j], 1 ^ i ^ j)
cores = [core(a) for a in bits]
q = pair('q')
edge(*q)
F, S, D, B, guards = {}, {}, {}, {}, {}
for i, x in enumerate(links):
    F[i] = [('F', i, j) for j in range(n)]
    S[i] = [('S', i, j) for j in range(f)]
    guards[i] = iter(S[i][1:])
    for y in F[i] + S[i]:
        edge(x, y)
    edge(p, S[i][0])
    B[i] = pair('B', i)
    edge(*B[i])
    for s in bits:
        edge(B[i][s], links[2-2*(i//2)+s])
        D[i, s] = [('D', i, s, j) for j in range(d)]
        for y in D[i, s]:
            edge(x, y, s)
H = {(i, s): private(i, s) for i in range(4) for s in bits}
check(all(len(list(g)) == f-1-8*(d+6) for g in guards.values()))
print('prescribed n f d r', n, f, d, r, 'penalties per class', sorted({z[1] for z in H.values()}))

# Verify every edge's actual marking and every triangle, including across modules.
triangles, edges = [], Counter()
for x, row in adj.items():
    for y, col in row.items():
        if x < y:
            edges[col] += 1
            common = row.keys() & adj[y].keys()
            check(bool(common) == (col != -1))
            for z in common:
                if y < z:
                    check({col, row[z], adj[y][z]} == {0, 1})
                    check(not common.intersection(adj[z]))
                    triangles.append({x, y, z})
print('vertices bare sign0 sign1 triangles', len(adj), *(edges[c] for c in (-1, 0, 1)), len(triangles))

for a, (slots, gs) in enumerate(cores):
    all_core = gs.union(*slots)
    check({frozenset((u, v)) for u in all_core for v, c in adj[u].items()
           if c == -1 and v in all_core} == set(map(frozenset, slots)))
    other = set(links[2-2*a:4-2*a])
    local = [t for t in triangles if t <= all_core | other]
    counts = Counter()
    # All potential safe sets of size 31 or 32 miss at most one guard or slot.
    candidates = 0
    for lost in [None, *gs, *range(8)]:
        remaining = [s for j, s in enumerate(slots) if j != lost]
        for chosen in product(*remaining):
            candidates += 1
            take = (gs - {lost}).union(chosen)
            if any(t <= take for t in local):
                continue
            check(len({v[2] for v in chosen}) == 1)
            banned = sum(any(t <= take | {v} for t in local) for v in other)
            check(banned >= len(take)-30)
            counts[len(take), banned] += 1
    print('core', a, 'candidates', candidates, 'safe by (size,bans)', dict(sorted(counts.items())))


def induced(vertices, s):
    return {frozenset((u, v)) for u in vertices for v, t in adj[u].items()
            if v in vertices and t in (-1, s)}


for s in bits:
    rows = [{v for v, t in adj[x].items() if v not in boundary and t in (-1, s)}
            for x in links]
    for i, row in enumerate(rows):
        a = i//2
        mate = rows[i ^ 1]
        check(len(row) == n+f+d+20 and not row & mate)
        check(S[i][0] in row and adj[p][S[i][0]] == -1)
        # On this sign the opposite private family has disjoint guard squares.
        squares = set()
        for u, v in H[i, 1-s][0][:2*(d+6)]:
            square = {w for w in adj[u] if w[0] == 'S'}
            check(len(square) == 2 and not squares & square and square <= row)
            check(all(adj[z][w] == s for w in square for z in (u, v)))
            check(adj[u][v] == 1-s)
            squares.update(square)
        pairs = H[i, s][0] + [B[i]]
        ends = set().union(*pairs)
        check(not ends & (row | mate) and len(ends) == 2*(r+1))
        check(len(row) + len(pairs) == b-1)
        matching = set(map(frozenset, pairs))
        check(induced(row | ends, s) == matching)
        reserve = {v for j in F if j != i for v in F[j][:2]}
        check(len(reserve) == 6 and not reserve & (row | ends))
        check(induced(reserve | ends, s) == matching)
        if s != a:
            check(induced(row | ends | {root, links[i ^ 1]}, s) == matching)
        # Check the exceptional case of one new link row on this sign.
        # Assume the high trace lies in row + matching as proved on paper.
        c, cp = sorted(links[2-2*a:4-2*a], key=lambda v: adj[links[i]][v] == s)
        special = {links[i], next(v for v in B[i] if c in adj[v])}
        if s != a:
            special.add(root)
        check(not induced(special, s) and adj[links[i]][cp] == s)
        check(len({v for v in row if adj[v].get(c) == s}) >= 2)
        for size in (2, 3):
            for choice in combinations(boundary-special, size):
                if induced(set(choice), s):
                    continue
                forbidden = set(special)
                for v in choice:
                    forbidden.update(x for x, col in adj[v].items() if col in (-1, s))
                available = len(row-forbidden) + sum(bool(set(p)-forbidden) for p in pairs)
                check(available + size <= b)
        slots, gs = cores[a]
        for v in q:
            top = gs.union(F[i], F[i ^ 1], {v}, (slot[s] for slot in slots))
            check(len(top) == b and top - row - mate == {v})
            check(not induced(top | {root}, s))
print('8 orders verified on prescribed supports, pairs per matching', r+1)

print('single-sign special link rows, conditional high traces checked', 8)

# Use only the stated rank guarantees, with no inference from the scaled graph.
direct = 'xy yz xv zv yt uv vw wt tu'.split()


def masks(drop):
    return {''.join(I) for k in range(2, 8) for I in combinations('xyzuvwt', k)
            if not any(x in I and y in I for x, y in direct if x+y != drop)}


base = masks(None)
for drop in [None, *direct]:
    family = masks(drop)
    print(drop or 'base', *sorted(family - (base if drop else set()), key=lambda x: (len(x), x)))
    for mask in family:
        I = set(mask)
        check(len(I) <= 4)
        if I & set('uw'):
            continue
        if len(I) == 2:
            check(I & set('xzt') or I == set('yv'))  # broad T, opposite q points
        else:
            check(len(I) == 3 and 't' in I)
cut = masks('xv')
check(all(set(m) & set('xzvuw') for m in cut if len(m) == 2))
check({m for m in cut if len(m) >= 3 and not set(m) & set('uw')} == {'xzt', 'xvt'})
