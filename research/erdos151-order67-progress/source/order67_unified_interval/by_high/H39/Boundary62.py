"""Recheck the 62-edge floor outside a failed all-blue prescription."""
from hashlib import sha256
from pathlib import Path
import sys
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
if not __debug__:
    raise RuntimeError('Assertions required')
seeds = Path(sys.argv[1])
if seeds.is_dir():
    seeds = seeds / 'seeds'
if len(sys.argv) >= 3:
    census = Path(sys.argv[2])
else:
    base = next((p for p in Path(__file__).resolve().parents if p.name == 'order67_unified_interval'))
    census = base.parent / 'order67_exclude45/residual11_exc.txt'
assert sha256(seeds.read_bytes()).hexdigest() == '8e6bafd71376af18acdd2c91489f27a5ee7227054081c1977a6b2ceb8c7e7d5a'
assert sha256(census.read_bytes().replace(b'\r\n', b'\n')).hexdigest() == '79a3940a54df6b9b96455d74e075d03688181db685a2401d76761e2e09d8ef6e'

def bits(n):
    while n:
        yield ((n & -n).bit_length() - 1)
        n &= n - 1
pc = int.bit_count

def sign(g, U, L):
    return tuple(sorted(((L >> i & 1, pc(g[i] & U), pc(g[i] & U & L)) for i in bits(U))))

# U is the set of W positions in a seed. X positions must contain an edge.
templates = defaultdict(list)
for line in seeds.open():
    n, *row = map(int, line.split())
    g = row[:n]
    F = (1 << n) - 1
    L = F ^ row[n]
    for X in range(1 << n):
        if X & L or not any((g[i] & X for i in bits(X))):
            continue
        U = F ^ X
        templates[n, sign(g, U, L)].append((g, U, L, X))
        if n == 8:
            assert pc(L) <= 5
            if pc(X) == 2 and pc(L) == 5:
                i, = bits(U ^ L)
                assert pc(g[i] & L) >= 3
        if n == 9 and pc(X) == 2 and (pc(L) >= 6):
            assert all((pc(g[i] & L) <= 2 for i in bits(L)))

def matches(g, U, L, d):
    """All seed embeddings of the induced W link, with each X slot projected onto W."""
    for h, V, J, X in templates.get((d, sign(g, U, L)), ()):
        p = list(bits(U))
        a = [i for i in sorted(p, key=lambda i: (pc(g[i] & U), L >> i & 1))]
        m = {}

        def rec(j, rest):
            if j == len(a):
                yield tuple(sorted((sum((1 << x for x in p if h[j] >> m[x] & 1)) for j in bits(X))))
                return
            i = a[j]
            for k in bits(rest):
                if L >> i & 1 != J >> k & 1 or pc(g[i] & U) != pc(h[k] & V) or pc(g[i] & U & L) != pc(h[k] & V & J):
                    continue
                if all((g[i] >> x & 1 == h[k] >> y & 1 for x, y in m.items())):
                    m[i] = k
                    yield from rec(j + 1, rest ^ 1 << k)
                    del m[i]
        yield from rec(0, V)

@cache
def exact(G, U, L, d):
    return set(matches(G, U, L, d))

def colour(g, ro):
    """Choose W colours and at most one blue X slot at each known star. Verify the result directly."""
    edges = [(i, j) for i in n for j in bits(g[i]) if i < j]
    e = {x: i + 1 for i, x in enumerate(edges)}
    clauses = []
    for i, j, k in combinations(n, 3):
        if (i, j) in e and (i, k) in e and ((j, k) in e):
            t = (e[i, j], e[i, k], e[j, k])
            clauses.extend([t, tuple((-i for i in t))])
    z = len(e)
    x = {}
    for i in ro:
        for j in range(len(ro[i])):
            z += 1
            x[i, j] = z
            for k in range(j):
                clauses.append((-z, -x[i, k]))
    for i, j in edges:
        A = [x[i, h] for h, m in enumerate(ro.get(i, ())) if m >> j & 1]
        B = [x[j, h] for h, m in enumerate(ro.get(j, ())) if m >> i & 1]
        for a in A:
            for b in B:
                clauses.append((-e[i, j], -a, -b))
        if max(len(A), len(B)) > 1 or (i not in ro and j not in ro):
            clauses.append((e[i, j],))
        elif A or B:
            clauses.append((e[i, j], *A, *B))

    def sat(L):
        if not L:
            return ()
        t = min(L, key=len)
        if not t:
            return None
        for j in t[:1] if len(t) == 1 else [t[0], -t[0]]:
            q = sat([tuple((a for a in q if a != -j)) if -j in q else q for q in L if j not in q])
            if q is not None:
                return (j, *q)
        return None
    # No unsatisfiability result is used. Check every returned colouring directly.
    assignment = sat(clauses)
    assert assignment is not None
    blue = {i for i in assignment if i > 0}
    for i, j, k in combinations(n, 3):
        if (i, j) in e and (i, k) in e and ((j, k) in e):
            assert 0 < len(blue.intersection((e[i, j], e[j, k], e[i, k]))) < 3
    for i in ro:
        assert sum((a in blue for (j, h), a in x.items() if i == j)) <= 1
    for i, j in edges:
        A = [x[i, h] for h, m in enumerate(ro.get(i, ())) if m >> j & 1]
        B = [x[j, h] for h, m in enumerate(ro.get(j, ())) if m >> i & 1]
        if i in ro and j in ro:
            assert len(A) == len(B)
        if e[i, j] in blue:
            assert not (blue.intersection(A) and blue.intersection(B))
        else:
            assert i in ro or j in ro
            k = max(len(A), len(B))
            assert k == 0 or (k == 1 and blue.intersection(A + B))

def settle(g, opt, cols):
    """Require a shared column mask per slot and matching counts on each common edge."""
    while all(opt.values()):
        want = {i: set().union(*A) for i, A in opt.items()}
        cols = [a for a in cols if all((not a >> i & 1 or a & g[i] in want[i] for i in opt))]
        can = {i: {a & g[i] for a in cols if a >> i & 1} for i in opt}
        nxt = {i: {a for a in A if set(a) <= can[i]} for i, A in opt.items()}
        for i in opt:
            for j in bits(g[i]):
                if j in opt:
                    deg = {sum((b >> i & 1 for b in a)) for a in opt[j]}
                    nxt[i] = {a for a in nxt[i] if sum((b >> j & 1 for b in a)) in deg}
        if opt == nxt:
            break
        opt = nxt
    if not all(opt.values()):
        return
    lookup = [i for i in opt if len(opt[i]) > 1]
    if not lookup:
        colour(g, {i: next(iter(opt[i])) for i in opt})
        counts['verified colourings'] += 1
        return
    i = min(lookup, key=lambda i: len(opt[i]))
    for r in opt[i]:
        settle(g, {**opt, i: {r}}, cols)
n = range(11)
counts = Counter()

def census_check(code):
    """Try all light sets and all promotions of eligible nines to unrestricted stars."""
    g = tuple((sum((1 << j for j in n if i != j and code >> (max(i, j) * (max(i, j) - 1) // 2 + min(i, j)) & 1)) for i in n))
    d = tuple(map(pc, g))
    potential = sum((1 << i for i in n if d[i] <= 6))
    # Sum of degrees on W equals e(W) plus the number of edges meeting W.
    budget = 61 + pc(code)
    heavy_min = [max(9, z + 2) for z in d]
    light_floor = sum(heavy_min) - budget
    if pc(potential) < light_floor:
        return

    @cache
    def fits(i, L, deg):
        return (deg, sign(g, g[i], L)) in templates
    for L in range(2048):
        if L & ~potential or pc(L) < light_floor:
            continue
        if not all((fits(i, L & g[i], 8) for i in bits(L))):
            continue
        low = [8 if L >> i & 1 else heavy_min[i] for i in n]
        for i in n:
            if low[i] == 9 and (not fits(i, L & g[i], 9)):
                low[i] += 1
        spare = budget - sum(low)
        if spare < 0:
            continue
        counts['graph/light masks'] += 1
        nines = [i for i in n if low[i] == 9]
        for k in range(min(spare, len(nines)) + 1):
            for promoted in combinations(nines, k):
                counts['degree cases'] += 1
                options = {i: exact(g, g[i], L & g[i], low[i]) for i in n if low[i] <= 9 and i not in promoted}
                settle(g, options, range(1, 2048))
    exact.cache_clear()


for line in census.read_text().splitlines():
    counts['W graphs'] += 1
    census_check(int(line.split()[1]))
print(dict(counts))
assert counts == {'W graphs': 1001, 'graph/light masks': 387, 'degree cases': 449, 'verified colourings': 88}
