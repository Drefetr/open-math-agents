"""Check the return formula and the orientation separation. No Ramsey search."""
from itertools import combinations, product
from random import Random

from candidate_reset import safe, compatible
from contact_tables import edge, add, subs, triangle_free
from exterior_rows import conflicts
from heavy_wiring import graph
from joint_parts import cap


def formula():
    rng = Random(151)
    external_tips = 0
    for _ in range(160):
        W, D = set(range(5)), set(range(4))
        g = graph(5, [(u, v) for u, v in combinations(W, 2)
                      if rng.random() < .35 and u % 2 != v % 2])
        R, Q = [{i: {v for v in W if rng.random() < .32} for i in D}
                for _ in range(2)]
        pairs = [(i, j) for i, j in combinations(D, 2)
                 if not R[i] & R[j] and rng.random() < .8]
        J = graph(4, pairs[:5])
        out = {v: g[v].copy() for v in W}
        for rows in R, Q:
            for i in sorted(D):
                v = add(out)
                for x in rows[i]:
                    edge(out, v, x)
        for i, j in pairs[:5]:
            edge(out, i+5, j+5)
        bans, source = conflicts(out), conflicts(J)
        P = {i for i in D if rng.random() < .6}
        reduced = {v: out[v] - {5+i for i in D-P} for v in out if v-5 not in D-P}
        partial_source = conflicts({i: J[i] & P for i in P})
        best = partial = 0
        for T in subs(W):
            if not safe(T, bans):
                continue
            I, K = [{i for i in D if compatible(g, rows[i], T)} for rows in (R, Q)]
            rho = max(len(A) for A in subs(I) if safe(A, source))
            if any(J[i] & J[j] and not J[i] & J[j] & I
                   for i, j in combinations(I, 2) if j in J[i]):
                external_tips += 1
            best = max(best, len(T)+len(K)+rho)
            restricted = max(len(A) for A in subs(I & P) if safe(A, partial_source))
            partial = max(partial, len(T)+len(K)+restricted)
        assert cap(reduced) <= partial
        assert cap(out) == best
    assert external_tips
    return external_tips


def cycle(r):
    D = set(range(r))
    E = [frozenset((i, (i+1) % r)) for i in range(r)]
    # A source/sink assignment, required since every chord is forbidden.
    assert any(all(len(A & e) == 1 for e in E) for A in subs(D)) == (r % 2 == 0)
    for e in E:
        assert any(all(len(A & f) == 1 for f in E if f != e) for A in subs(D))
    # Price all choices of options for a comb tree. Private pairs are
    # optimized exactly. Switch loss is counted from both occupied children.
    best = {A: -2*r for A in subs(D)}
    for choices in product(*(subs(e) for e in E)):
        loss = 2*sum(bool(choices[j]) and any(choices[j+1:]) for j in range(r-1))
        seen = frozenset().union(*choices)
        bonus = sum(map(len, choices))-loss
        best[seen] = max(best[seen], bonus)
    for A in subs(D):
        score = max(bonus-len(seen-A) for seen, bonus in best.items())
        assert score == max(len(A & e) for e in E)
        alpha = max(len(S) for S in subs(A) if not any(e <= S for e in E))
        assert alpha <= 1+len(A)-score


def physical():
    # Check the actual cap witnesses for the 5-cycle and their copy extensions.
    D = set(range(5))
    E = [frozenset((i, (i+1) % 5)) for i in D]
    g = graph(8, [(5, 6), (5, 7), (6, 7)])
    B, leaves = set(), set()
    for A in subs(D):
        if len(A) == 1 or (len(A) == 2 and A not in E):
            b, t = add(g), add(g)
            B.add(b)
            leaves.add(t)
            for v in A | {5, t}:
                edge(g, b, v)
    private, options, switches = {}, [], []
    for i in D:
        private[i] = {add(g), add(g)}
        for v in private[i]:
            edge(g, i, v)
    for e in E:
        bundle = set()
        for i in e:
            z = add(g)
            edge(g, z, min(private[i]))
            bundle.add(z)
        options.append(bundle)
    for j in range(4):
        for _ in range(2):
            x, y = add(g), add(g)
            switches.append((x, y))
            edge(g, x, y)
            for z in options[j]:
                edge(g, x, z)
            for z in set.union(*options[j+1:]):
                edge(g, y, z)
    out = {v: g[v]-{5} for v in g if v != 5}
    second = {i: len(g)+i for i in D}
    for i, v in second.items():
        out[v] = set()
        for w in g[i] | B | {7}:
            edge(out, v, w)
    for e in E:
        edge(out, *e)
    assert triangle_free(out) and len(out) == len(g)+4
    old, new = conflicts(g), conflicts(out)
    for e, bundle in zip(E, options):
        T = {6} | leaves | bundle | set.union(*(private[i] for i in D-e))
        T |= {x if not g[x] & bundle else y for x, y in switches}
        assert len(T)+3 == 10+8+len(B)+2
        assert safe(T | e | {5}, old)
        assert {i for i in D if safe(T | {i}, new)} == e
        assert safe(T | {second[i] for i in e} | {min(e)}, new)
    return len(g), len(out)


if __name__ == "__main__":
    print("160 formula checks, traces with outside template tips", formula())
    for r in (5, 6, 7):
        cycle(r)
    print("cycle option and orientation checks passed, physical orders", physical())
