"""Rebuild the short two- and three-site games and the optional count audit.
Run with Python 3.10+ beside PairGame.lean. Search is untrusted. PairRounds
checks the resulting strategies with Lean's kernel, and PairCounts runs
independently on the tables reduced by the checked strategies.
"""
from pathlib import Path
from itertools import product, combinations, permutations
from functools import lru_cache
from collections import defaultdict, Counter
import re, ast
here = Path(__file__).resolve().parent
base = here.parent

def read(path):
    return (base / (path + '.lean')).read_text()
book = [ast.literal_eval(x) for x in re.findall('⟨(\\[[\\d, ]*\\], \\[[\\d, ]*\\], \\[[\\d, ]*\\])⟩', read('pathrank/Data'))]
chosen = list(map(int, re.findall('^  ⟨(\\d+), \\[', read('master/SmallScreenDirect'), flags=re.M)))
blocked = list(map(int, re.findall('⟨quietEntries\\[\\d+\\]\\?\\.getD ⟨0,\\[\\]⟩, (\\d+), ', read('master/SmallScreenPairData'))))
graphs = [book[i][0] for i in chosen]

def need(idx):
    i = chosen[idx]
    g, p, m = book[i]
    n = len(g)
    for W in range(1 << n):
        if W in m:
            continue
        H = (1 << n) - 1 ^ W
        if H & blocked[idx]:
            continue
        L = [x for x in range(n) if H >> x & 1]
        if any((g[x].bit_count() > (3 if n == 8 else 4) for x in L)):
            continue
        if n == 8 and any(((g[x] & H).bit_count() > 1 for x in L)):
            continue
        pairs = [(x, y) for x, y in combinations(L, 2) if g[x] >> y & 1]
        if not pairs:
            continue
        yield (H, next((j for j, (r, p, m) in enumerate(book) if r == g and W in m), None), pairs)
cases = [list(need(i)) for i in range(len(graphs))]

@lru_cache(None)
def solver(idx, x):
    """Search for assignments on the link with position x removed."""
    g = graphs[idx]
    E = [(i, j) for j in range(len(g)) for i in range(j) if g[j] >> i & 1 and i != x and (j != x)]
    F = [(i, j, 1 << i | 1 << j) for i, j in E]

    def fixed(w):
        return (sum((1 << i for i, (_, _, a) in enumerate(F) if a & w == a)), sum((1 << i for i, (_, _, a) in enumerate(F) if not a & w)))
    candidates = [(s, *fixed(s)) for s in range(1 << len(g)) if not s >> x & 1]
    plans = []
    X = g[x]
    n = X.bit_count()
    for s, a, b in candidates:
        if s & X in (0, X) or (n == 4 and (s & X).bit_count() != 2):
            plans.append((a, b, s, s))
        else:
            for t, u, v in candidates:
                if t < s and (not (a & v or b & u)) and ((s ^ t) & X == X or (n == 2 and (s ^ t) & X)):
                    plans.append((a | u, b | v, s, t))
    plans.sort(key=lambda p: (p[0] | p[1]).bit_count())
    P = []
    for a, b, s, t in plans:
        if any((u & a == u and v & b == v for u, v, _, _ in P)):
            continue
        P.append((a, b, s, t))
    plans = P

    def play(y):
        """Each branch writes only signs guaranteed at a second light position."""
        C = [(i, j) for i, e in enumerate(E) for j in e if y in e and j != y]
        assert len(C) == g[y].bit_count() - 1
        for (j, r), (k, t) in combinations(C, 2):
            if len(C) == 3:
                yield (('same', y, r, t), [(1 << j | 1 << k, 0), (0, 1 << j | 1 << k)])
            else:
                for a, b in product(range(2), repeat=2):
                    yield (('either', y, r, a, t, b), [(1 - a << j, a << j), (1 - b << k, b << k)])
        if len(C) == 3:
            for j, r in C:
                for a in range(2):
                    yield (('one', y, r, a), [(1 - a << j, a << j)])

    @lru_cache(None)
    def rec(z, o, ys, d):
        """Known zero and one edge masks, unqueried light sites and depth budget."""
        trial = [(a & ~z, b & ~o, s, t) for a, b, s, t in plans if not (a & o or b & z)]
        for a, b, s, t in trial:
            if not (a or b):
                return (('win', s, t),)
        if d <= 0 or not trial:
            return

        def attempt(action, br, ys):
            l = [action]
            for a, b in br:
                g = rec(z | a, o | b, ys, d - 1)
                if g is None:
                    return
                l.append(g)
            return tuple(l)
        if ys:
            y = ys[0]
            for action, br in play(y):
                sol = attempt(action, br, ys[1:])
                if sol:
                    return sol
        known = z | o | sum((1 << i for i, edge in enumerate(E) if any((y in edge for y in ys))))
        seen = set()
        for a, b, _, _ in trial:
            for j in range(len(E)):
                if j in seen or not (a | b) >> j & 1 or known >> j & 1:
                    continue
                seen.add(j)
                sol = attempt(('read', *E[j]), [(1 << j, 0), (0, 1 << j)], ys)
                if sol:
                    return sol

    def solve(ys):
        for d in range(1, 5):
            sol = rec(0, 0, ys, d)
            if sol:
                return sol
    return solve

def search():
    from collections import defaultdict
    result = defaultdict(list)
    for idx, c in enumerate(cases):
        for x, y in {p for h, j, ps in c for p in ps}:
            for i, z in [(x, y), (y, x)]:
                sol = solver(idx, i)((z,))
                if sol:
                    result[idx].append((i, z, sol))
                    break
    print(Counter(((graphs[idx][i].bit_count(), graphs[idx][z].bit_count()) for idx, L in result.items() for i, z, s in L)))
    print(Counter(((len(graphs[i]), j is None, any((tuple(sorted([x, y])) in ps for x, y, s in result[i]))) for i, c in enumerate(cases) for h, j, ps in c)))
    return result
won = search()
result = defaultdict(list)
for idx, c in enumerate(cases):
    g = graphs[idx]
    if len(g) < 9:
        continue
    masks = [h for h, j, ps in c if j is None and (not any((tuple(sorted([x, y])) in ps for x, y, t in won[idx])))]
    if not masks:
        continue
    for x in range(len(g)):
        if g[x].bit_count() > 4:
            continue
        others = [y for y in range(len(g)) if g[x] >> y & 1 and 3 <= g[y].bit_count() <= 4]
        for n in range(2, len(others) + 1):
            for B in combinations(others, n):
                q = sum((1 << y for y in B)) + (1 << x)
                if not any((h & q == q for h in masks)):
                    continue
                for ys in permutations(B):
                    sol = solver(idx, x)(ys)
                    if sol:
                        result[idx].append((x, list(ys), sol))
                        masks = [h for h in masks if h & q != q]
                        break
        solver.cache_clear()

def emit(t, g, i):
    a = t[0]
    if a[0] == 'win':
        _, s, u = a
        if g[i].bit_count() == 4:
            return f'(.win {s})'
        if s != u:
            assert (s ^ u) & g[i] == g[i]
            return f'(.twin {s} {u})'
        assert s & g[i] in (0, g[i])
        return f'(.plain {s} {str(s & g[i] == 0).lower()})'
    if a[0] == 'one':
        a = (*a[:3], str(bool(a[3])).lower())
    if a[0] == 'either':
        a = (*a[:3], str(bool(a[3])).lower(), a[4], str(bool(a[5])).lower())
    return '(.' + ' '.join(map(str, a)) + ' ' + ' '.join((emit(z, g, i) for z in t[1:])) + ')'

def write(L, mod='PairRounds'):
    out = 'import order67_lean.master.PairGame\n\n/-! Winning games for light sites on the eight- and nine-vertex links. -/\nnamespace Erdos151.Order67.Master.PairGame\nset_option maxHeartbeats 0\nset_option maxRecDepth 10000\n\n'
    allnames = []
    for i in range(68):
        if not L.get(i):
            continue
        g = graphs[i]
        out += f'private def r{i} : List Nat := {g}\nlocal instance : NeZero r{i}.length := ⟨by decide⟩\n'
        for x, ys, t in L[i]:
            nm = 'p' + str(len(allnames))
            allnames.append(nm)
            c = [x] + ys
            out += f'private def {nm} : Round := ⟨r{i}, {c}, {x},\n  {emit(t, g, x)}⟩\n'
    out += '\ndef rounds : List Round := [' + ', '.join(allnames) + ']\n\n'
    out += 'theorem rounds_ok : rounds.all Round.ok = true := by decide +kernel\n\n'
    out += 'end Erdos151.Order67.Master.PairGame\n'
    (here / (mod + '.lean')).write_text(out)
L = won
M = result
R = {i: [(x, [y], t) for x, y, t in row] + M[i] for i, row in L.items()}

def residual(i, h):
    return not any((h >> x & 1 and all((h >> y & 1 for y in ys)) for x, ys, t in R[i]))
print(Counter(((len(graphs[i]), j is None, residual(i, h)) for i, c in enumerate(cases) for h, j, ps in c)))
write(R)

def count(i):
    return sum((residual(i, h) for h, j, ps in cases[i]))

def gen(end=68):
    s = 'import order67_lean.master.PairFrontier\n\n/-! Exact size of the residual two-star domain, by row checks. -/\nnamespace Erdos151.Order67.Master.PairGame\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\ndef oneSize (l : List SpokeData) (i : Nat) : Nat :=\n  ((l[i]?).map (fun d => (remaining d).length)).getD 0\n\n'
    for i in range(end):
        s += f'private theorem c{i} : oneSize spokeData {i} = {count(i)} := by decide +kernel\n'
    s += f"\ntheorem sizes : rounds.length = 133 ∧\n    ((List.range spokeData.length).map (oneSize spokeData)).sum = {sum((count(i) for i in range(end)))} := by\n  constructor\n  · rfl\n  change [{', '.join((f'oneSize spokeData {i}' for i in range(end)))}].sum = _\n  simp only [{', '.join((f'c{i}' for i in range(end)))}]\n  rfl\n" if end == 68 else ''
    s += '\n#print axioms PairRemainder.words\n#print axioms PairRemainder.test\n\nend Erdos151.Order67.Master.PairGame\n'
    (here / 'PairCounts.lean').write_text(s)
gen()
