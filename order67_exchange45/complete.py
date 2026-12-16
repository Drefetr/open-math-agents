"""Check all surviving degree-six matrices. Requires python-sat."""

import os, sys
from cases import L, graph, parse, independent, sig, combinations
from pysat.solvers import Solver

from functools import lru_cache


def edges(a):
    return [(i, j) for i, h in enumerate(a) for j in h if i < j]


def read(f):
    with open(f) as file:
        for line in file:
            key, z = line.split(" ; ", 1)
            assert len(key) == 12 and key[0] == "K"
            t = int("".join(format(ord(c) - 63, "06b") for c in key[1:])[::-1], 2)
            a = graph(t, 12)
            assert min(map(len, a)) >= 5 and max(map(len, a)) == 6
            M = next(parse(str(t) + " ; " + z, 12))[1]
            assert set(M) == set(range(12))
            yield t, a, M


def subsets(n):
    for m in range(1 << n):
        yield {i for i in range(n) if m >> i & 1}


# Signatures of a link split into two parts, one distinguished vertex on the S side.
@lru_cache(None)
def tables():
    rt = set()
    st = set()
    for a in L:
        if max(map(len, a)) > 4:
            continue
        for i, h in enumerate(a):
            m = set(range(len(a))) - h - {i}
            st.add((len(h), sig(a, m)))
        for cc in subsets(len(a)):
            if not 2 <= len(cc) <= 4 or independent(a, cc):
                continue
            m = set(range(len(a))) - cc
            rt.add((sig(a, m), sig(a, cc)))
    return rt, st


def options(a):
    rt, st = tables()
    u = [sig(a, h) for h in a]
    can = [set() for _ in range(12)]
    for q in range(12):
        for l, r in rt:
            if u[q] == l:
                can[q].add(r)
    row = [[] for _ in range(5)]
    for m in subsets(12):
        if not 3 <= len(m) <= 6 or any(not independent(a, a[i] & m) for i in m):
            continue
        k = sig(a, m)
        for d in range(2, 5):
            if (d, k) in st:
                row[d].append(m)
    return can, row


def autos(a):
    p = []

    def visit():
        i = len(p)
        if i == len(a):
            yield tuple(p)
            return
        for j in range(len(a)):
            if (
                j not in p
                and len(a[j]) == len(a[i])
                and all((k in a[i]) == (q in a[j]) for k, q in enumerate(p))
            ):
                p.append(j)
                yield from visit()
                p.pop()

    yield from visit()


def solve(a, M, b, tables0):
    can, row = tables0
    R = set(range(12))
    S = set(range(9))

    # A variable per cross edge. A selector for each permitted neighbourhood.
    def e(x, u):
        return 1 + 9 * x + u

    cnf = []
    new = 108

    def var():
        nonlocal new
        new += 1
        return new

    def implies(p, terms):
        cnf.extend([[-p, j] for j in terms])

    W = [var() for _ in S]
    Z = [var() for _ in R]
    # Select a lexicographically least member of the orbit under relabelling R.
    for p in autos(a):
        prefix = []
        for i in R:
            if p[i] == i:
                continue
            for j in S:
                l, r = e(i, j), e(p[i], j)
                cnf.append(prefix + [-l, r])
                h = var()
                cnf.extend([[-h, -l, r], [-h, l, -r], [h, -l, -r], [h, l, r]])
                prefix = [-h] + prefix
            break
    choices = []
    for x in R:
        dom = []
        for n in [8, 9]:
            for h in combinations(S, n - len(a[x])):
                c = set(h)
                if sig(b, c) not in can[x]:
                    continue
                centres = [j for j in c if independent(b, c - {j})]
                if centres and not M[x]:
                    continue
                if len(c) == 2 and any(not a[x] & a[y] for y in a[x]):
                    continue
                dom.append((c, centres))
        if not dom:
            return None
        choices.append(dom)
    doms = []
    for x in R:
        ids = []
        for c, centres in choices[x]:
            p = var()
            ids.append(p)
            implies(p, [e(x, u) if u in c else -e(x, u) for u in S])
            implies(p, [Z[x] if len(c) + len(a[x]) == 9 else -Z[x]])
        doms.append(ids)
        for j in S:
            for bval in [False, True]:
                cnf.append(
                    [(-1 if bval else 1) * e(x, j)]
                    + [p for p, (h, _) in zip(ids, choices[x]) if (j in h) == bval]
                )
        cnf.append(ids)
    for i, j in edges(a):
        if not a[i] & a[j]:
            for p, (c, _) in zip(doms[i], choices[i]):
                cnf.append(
                    [-p]
                    + [
                        q
                        for q, (h, _) in zip(doms[j], choices[j])
                        if len(c & h) >= 2 and independent(b, c & h)
                    ]
                )
    for u in S:
        ids = []
        opts = []
        for m in row[len(b[u])]:
            p = var()
            ids.append(p)
            opts.append(m)
            implies(p, [e(x, u) if x in m else -e(x, u) for x in R])
            implies(p, [W[u] if len(b[u]) + len(m) == 8 else -W[u]])
        for x in R:
            for bval in [False, True]:
                cnf.append(
                    [(-1 if bval else 1) * e(x, u)]
                    + [p for p, m in zip(ids, opts) if (x in m) == bval]
                )
            good = [p for p, m in zip(ids, opts) if x in m and m - {x} in M[x]]
            for q, (c, centres) in zip(doms[x], choices[x]):
                if len(c) <= 3 and u in centres:
                    cnf.append([-q] + good)
        cnf.append(ids)

    def common(P, Q, pair, other, weights):
        for i, j in pair:
            k = len(P[i] & P[j])
            hits = []
            for x in other:
                y, z = Q(i, x), Q(j, x)
                h = var()
                hits.append(h)
                implies(h, [y, z])
                cnf.append([h, -y, -z])
            for sub in combinations(hits, len(hits) + k - 1):
                cnf.append(list(sub))
            for sub in combinations(hits, 5 - k):
                cnf.append([-h for h in sub])
            for sub in combinations(hits, 4 - k):
                cnf.append([weights[i], weights[j]] + [-h for h in sub])

    common(a, e, edges(a), S, Z)
    b1 = [v | {9} for v in b]
    common(b1, lambda i, j: e(j, i), edges(b), R, W)
    for i, j in edges(a):
        for u, v in edges(b):
            cnf.append([-e(i, u), -e(i, v), -e(j, u), -e(j, v)])
    for i in R:
        for u in S:
            support = [e(i, j) for j in b[u]] + [e(j, u) for j in a[i]]
            for j in range(len(support)):
                cnf.append([-e(i, u)] + support[:j] + support[j + 1 :])
            for sub in combinations(support, 5):
                cnf.append([-e(i, u)] + [-l for l in sub])
    with Solver(name=os.getenv("SAT", "cadical195"), bootstrap_with=cnf) as solver:
        for _ in range(10000):
            if not solver.solve():
                return None
            sol = set(solver.get_model())
            Q = [set(h) | {12 + u for u in S if e(i, u) in sol} for i, h in enumerate(a)]
            Q += [
                {12 + j for j in b[u]} | {21} | {i for i in R if e(i, u) in sol} for u in range(9)
            ]
            Q.append(set(range(12, 21)))
            bad = False
            for i, h in enumerate(Q[:-1]):
                if sig(Q, h) in FULL:
                    continue
                bad = True
                if i < 12:
                    cells = {(x, u) for x in (h & R) | {i} for u in S if x == i or 12 + u in h}
                else:
                    cells = {
                        (x, u) for u in b[i - 12] | {i - 12} for x in R if u == i - 12 or x in h
                    }
                solver.add_clause([-e(x, u) if e(x, u) in sol else e(x, u) for x, u in cells])
            if not bad:
                return Q
        raise RuntimeError("model limit")


FULL = {sig(a, set(range(len(a)))) for a in L}


def work(i):
    t, a, M = list(read("obj/det62"))[i]
    opts = options(a)
    count = 0
    for j, b in enumerate(L):
        if len(b) != 9 or max(map(len, b)) > 4:
            continue
        if len(edges(b)) < t.bit_count() - 22:
            continue
        Q = solve(a, M, b, opts)
        print(t, j, bool(Q), flush=True)
        assert Q is None, Q
        count += 1
    return count


if __name__ == "__main__":
    assert len(list(read("obj/det62"))) == 5
    if len(sys.argv) > 1:
        work(int(sys.argv[1]))
    else:
        assert sum(map(work, range(5))) == 182
