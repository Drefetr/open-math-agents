"""Independent paired-slot search over a finite family of small graphs."""
from itertools import combinations, product
from family import base, CORE, PROTECT
from host import adjacency, bits, free, pack, read_host, require, safe_witness
from decide import edits, independent

# Each list gives one boundary vertex and an independent subset of the
# opposite module. The four rows are pairwise disjoint.
ROWS = [[2, 48, 49, 50, 51, 52, 53, 59], [3, 38, 41, 47, 54, 55, 56, 57, 58],
        [4, 7, 24, 25, 27, 29, 32, 34], [5, 22, 23, 26, 28, 30, 31, 33]]


def pairing(slots):
    """1 matches equal bits, 0 matches opposite bits across shores.

    At disjoint indices use asymmetric matchings. At intersecting
    indices never match endpoints touching the same target.
    """
    return [[int(a < b) if set(a).isdisjoint(b)
             else int(a[0] == b[1] or a[1] == b[0])
             for b in slots] for a in slots]


def index(n, t, d, i, b):
    return 60+n+2*(t*d+i)+b


def build(n, slots):
    t = len(slots)
    M = pairing(slots)
    h = base()
    h.update(n=60+n+4*t, cap=23+t, terminal=list(range(60+n+4*t)))
    E = h['edges']
    for a, b in combinations(range(n), 2):
        if (a, b) not in slots:
            E.append([60+a, 60+b])
    for d, i in product(range(2), range(t)):
        u = index(n, t, d, i, 0)
        E.append([u, u+1])
        for z in range(2):
            for w in ROWS[2*d+z] + [60+slots[i][z]]:
                E.append([w, u+z])
    for i, j, z in product(range(t), range(t), range(2)):
        E.append([index(n, t, 0, i, z), index(n, t, 1, j, z ^ 1 ^ M[i][j])])
    return h


def domain(n):
    """List all labelled triangle-free graphs of complement degree at most 3."""
    pairs = list(combinations(range(n), 2))

    def visit(i, graph, missing, slots):
        if i == len(pairs):
            yield slots
            return
        a, b = pairs[i]
        if not graph[a] & graph[b]:
            g = graph[:]
            g[a] |= 1 << b
            g[b] |= 1 << a
            yield from visit(i+1, g, missing, slots)
        if max(missing[a], missing[b]) < 3:
            d = missing[:]
            d[a] += 1
            d[b] += 1
            yield from visit(i+1, graph, d, slots+[(a, b)])

    yield from visit(0, [0]*n, [0]*n, [])


def colouring(vertices, edges):
    for mask in range(1 << len(vertices)):
        left = {x for i, x in enumerate(vertices) if mask >> i & 1}
        if all((u in left) != (v in left) for u, v in edges):
            return pack(left), pack(set(vertices)-left)
    return None


def check_core():
    """Small rank certificates used for all extensions, computed on 60 labels."""
    data = base()
    info = read_host(data)
    E = {tuple(e) for e in data['edges']}
    G = adjacency(60, E)
    B = adjacency(60, E - {(i, j) for i, j, _ in data['sign']})
    tri = [t for t in combinations(range(60), 3) if all(e in E for e in combinations(t, 2))]
    R = list(map(pack, ROWS))
    require(all(free(G, r) for r in R) and all(not x & y for x, y in combinations(R, 2)),
            'attachment rows')
    require([r & 63 for r in R] == [4, 8, 16, 32], 'boundary')
    masks = [x | y for x in R[:2] for y in R[2:]]
    require(all(safe_witness(B, tri, ((1 << 60)-1) & ~p, 20) is None for p in masks),
            'mixed ambient bound')
    print('Four mixed base tests at safe size 20 passed')
    cert = {}
    for s, (g, shores) in enumerate(info['sides']):
        K, T = map(pack, PROTECT[s])
        require(free(g, K) and free(g, T) and not K & T and not (K | T) & ~CORE, 'K,T')
        for r, k in [(K, 17), (T, 18)]:
            require(safe_witness(g, [], CORE & ~r, k) is None, 'rank')
        for row, k in [(0, 18), (K, 16), (T, 17)]:
            require(all(safe_witness(g, [], CORE & ~(row | p), k) is None for p in masks),
                    'mixed ranks')
        tops = list(independent(g, CORE, 21))
        for d, (a, z) in enumerate(shores):
            require(not a & z, 'overlapping core anchors')
            union = a | z
            own, = [t for t in tops if not t & ~union]
            require(not own & (R[2*d] | R[2*d+1]), 'private top')
            # If no endpoint of an opposite slot touches the core top,
            # or just one does, the top could coexist with that slot.
            q = CORE & ~(union | T)
            for t in tops:
                if any(not t & R[i] for i in [2-2*d, 3-2*d]):
                    q &= t
            require(q, 'opposite point')
            pairs = {}
            for j in bits(own):
                other = CORE & ~union
                for t in tops:
                    if not t >> j & 1:
                        other &= t
                for y, v in [(1 << j, other), (other, 1 << j)]:
                    if y & ~T and v & ~K:
                        pairs[j] = (1 << next(bits(y & ~T)), 1 << next(bits(v & ~K)))
                        break
                require(j in pairs, 'uncovered release')
            cert[s, d] = (a, z, pairs, 1 << next(bits(q)))
            print('Sign, shore, top in anchors, opposite point', s, d, list(bits(own)),
                  next(bits(q)))
    return cert


def classify(n, slots, cert):
    """Yield key and explicit rows (None means excluded by forced labels)."""
    t = len(slots)
    F = list(range(60, 60+n))
    E = [(60+a, 60+b) for a, b in combinations(range(n), 2) if (a, b) not in slots]
    bip = colouring(F, E)
    for (s, d), (a, z, pairs, q) in cert.items():
        K, T = map(pack, PROTECT[s])
        x, w = [pack(index(n, t, d, i, b) for i in range(t)) for b in range(2)]
        for key, A, D in edits(a | x, z | w):
            release = (a | z | x | w) & ~(A | D)
            parts = bip
            if parts is None and release & CORE:
                parts = pairs.get(next(bits(release)))
            if parts is None and release & (x | w):
                i, b = divmod(next(bits(release))-index(n, t, d, 0, 0), 2)
                omit = 60+slots[i][1-b]
                # Place the released slot endpoint in V, and q in Y.
                H = [u for u in F if u != omit] + list(bits(release))
                f = [e for e in E if omit not in e]
                f.append((next(bits(release)), 60+slots[i][b]))
                parts = colouring(H, f)
                if parts is not None:
                    Y, V = parts
                    if release & Y:
                        Y, V = V, Y
                    parts = Y | q, V
            rows = None
            if parts is not None:
                Y, V = parts
                rows = [A, Y, D, K, V, K, T]
            yield f'{s}/{d}/{key}', rows


def scan():
    cert = check_core()
    print('order  edgeless  blocked-bip  nonbip  edits-yes/no by category (including keep)')
    for n in range(2, 9):
        counts = [0]*3
        answers = [[0, 0] for _ in counts]
        for slots in domain(n):
            h = build(n, slots)
            G = adjacency(h['n'], h['edges'])
            # All new edges must be bare, preserving every old marking.
            require(all(not G[i] & G[j] for i, j in h['edges'] if max(i, j) >= 60), 'mark')
            f = [(i, j) for i, j in combinations(range(n), 2) if (i, j) not in slots]
            cat = 0 if not f else 1 if colouring(list(range(n)), f) else 2
            counts[cat] += 1
            t = len(slots)
            results = dict(classify(n, slots, cert))
            require(len(results) == 96+8*t, 'edit count')
            for name, rows in results.items():
                answers[cat][int(rows is None)] += 1
                if rows is None:
                    require(cat == 2, 'unexpected failure')
                    continue
                A, Y, D, K, V, W, T = rows
                # K,T and original anchors already checked on each sign.
                # The two-point release uses one point per row, while
                # outside entries use only bare edges to the core.
                require(free(G, Y) and free(G, V) and not (Y | V) & (A | D)
                        and not Y & T and not V & K, 'row conflict')
        print(n, *counts, answers)


if __name__ == '__main__':
    scan()
