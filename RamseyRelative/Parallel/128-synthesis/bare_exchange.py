"""Finite physical checks for BareExchange, with no extremal-order search."""
from collections import Counter
from itertools import combinations
from random import Random

from candidate_reset import safe
from contact_tables import edge, subs
from exterior_rows import conflicts
from heavy_wiring import graph
from trace_omissions import independent_rank


def alter(g, added=(), lost=()):
    out = {v: row.copy() for v, row in g.items()}
    for x, y in added:
        edge(out, x, y)
    for x, y in lost:
        out[x].remove(y)
        out[y].remove(x)
    return out


def check(g, Q, stats, sharp=False):
    bans = conflicts(g)
    bare = frozenset(e for e in bans if len(e) == 2)
    marked = {frozenset((x, y)) for x in g for y in g[x]}-bare
    assert not (bare | marked) & Q
    augmented = alter(g, Q)
    assert conflicts(augmented) == bans | set(Q)
    caps = [s for s in subs(g) if safe(s, bans)]
    c = max(map(len, caps))
    tops = [s for s in caps if len(s) == c]
    large = [frozenset(s) for s in combinations(g, c+1)]
    records = {frozenset(e for e in bare if e <= s) for s in large
               if safe(s, (bans-bare) | Q)}
    assert all(records)
    defects = {e for e in bare if frozenset([e]) not in records}
    for e in bare:
        assert (e in defects) == (not any(safe(s, bans-{e}) and safe(s, Q)
                                          for s in large))
    legal = []
    for X in subs(bare):
        out = alter(augmented, lost=X)
        f = conflicts(out)
        assert f == (bans-X) | Q
        valid = not any(safe(s, f) for s in large)
        assert valid == (not any(R <= X for R in records))
        if valid:
            legal.append(X)
        stats['deletions'] += 1
    maximal = [X for X in legal if not any(X < Y for Y in legal)]
    for X in maximal:
        for e in bare-X:
            assert any(e in R and R <= X | {e} for R in records)
    q = len(Q)
    if sharp:
        assert max(map(len, legal)) == q
        assert defects == bare
        assert {R for R in records if not any(S < R for S in records)} == {
            frozenset(S) for S in combinations(bare, q+1)}
    if max(map(len, legal)) <= q and q == 1:
        for e, f in combinations(defects, 2):
            assert frozenset([e, f]) in records
            assert safe(e | f, (bans-{e, f}) | Q)
            stats['joint pairs'] += 1
    for e in marked:
        after = conflicts(alter(augmented, lost=[e]))
        baseline = conflicts(alter(g, lost=[e]))
        assert after == baseline | Q
        for s in large:
            if safe(s, after):
                assert e <= s and any(e < t <= s for t in bans)
                assert all(s-{x} in tops for x in e)
                stats['marked witnesses'] += 1
    for i in set.intersection(*(set(e) for e in Q)):
        Y = set().union(*Q)-{i}
        B = {x for x in g[i] if frozenset((i, x)) in bare}
        trace = {s & B for s in tops if not s & (Y | {i}) and
                 all(not g[x] & g[i] & s for x in g[i] & s)}
        star = {frozenset((i, x)) for x in B}
        assert trace == {frozenset().union(*R)-{i} for R in records if R <= star}
        for X in subs(B):
            if any(t <= X for t in trace):
                continue
            if not any(not any(t <= X | {z} for t in trace) for z in B-X):
                assert all(any(t-X == {z} for t in trace) for z in B-X)
            stats['pivot tests'] += 1
        for x in g[i]:
            f = conflicts(alter(augmented, lost=[(i, x)]))
            for s in large:
                if safe(s, f):
                    assert not Y & s
                    for y in Y:
                        left = {e-{y} for e in bans if y in e and e-{y} <= s-{i}}
                        right = {e-{y} for e in bans if y in e and e-{y} <= s-{x}}
                        assert left == right and left
                    stats['shared blockers'] += 1


def random_check(rng, stats):
    g = graph(7, [])
    for x, y in combinations(g, 2):
        if rng.random() < .36 and all(not g[v] & g[x] & g[y] for v in g[x] & g[y]):
            edge(g, x, y)
    i = rng.choice(list(g))
    Y = set()
    for y in rng.sample(list(g), len(g)):
        if y != i and y not in g[i] and not g[y] & (g[i] | Y):
            Y.add(y)
    if Y:
        check(g, {frozenset((i, y)) for y in Y}, stats)


def cycle(k):
    n = 2*k+1
    g = graph(n, [(x, (x+1) % n) for x in range(n)])
    mask = (1 << n)-1
    assert independent_rank(g)(mask) == k
    for e in [(4, 5), (6, 7)]:
        assert independent_rank(alter(g, lost=[e]))(mask) == k+1
        assert independent_rank(alter(g, [(0, 4)], [e]))(mask) == k
    out = alter(g, [(0, 4)], [(4, 5), (6, 7)])
    assert independent_rank(out)(mask) <= k


if __name__ == '__main__':
    rng, stats = Random(151), Counter()
    for _ in range(100):
        random_check(rng, stats)
    for r, q in [(4, 1), (4, 2)]:
        g = graph(2*(r+q), [(2*i, 2*i+1) for i in range(r)])
        check(g, {frozenset((2*i, 2*i+1)) for i in range(r, r+q)}, stats, True)
    # Supply real alternative tips so a marked erasure can have a witness.
    g = graph(11, [(0, 1), (1, 2), (0, 2), (9, 10)])
    for i in range(3):
        edge(g, i, i+3)
        edge(g, (i+1) % 3, i+3)
        edge(g, i+3, i+6)
    check(g, {frozenset((0, 9))}, stats)
    for k in [4, 7, 18]:
        cycle(k)
    assert all(stats[name] for name in ['joint pairs', 'marked witnesses', 'shared blockers'])
    print(dict(stats))
    print('Sharp matching records and cycle exchanges passed')
