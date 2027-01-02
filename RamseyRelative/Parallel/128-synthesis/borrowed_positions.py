"""Local checks for BorrowedPositions.md. No Ramsey table required."""
from itertools import combinations, permutations
from cut_rewiring import edge, conflicts, powers
from private_cuts import graph


def selections(vertices, edges):
    # Incrementally check only conflicts completed at the last vertex.
    ending = {v: [] for v in vertices}
    for bad in conflicts(vertices, edges):
        ending[max(bad)].append(bad)
    def visit(todo, chosen):
        if not todo:
            yield chosen
            return
        v, *rest = todo
        yield from visit(rest, chosen)
        enlarged = chosen | {v}
        if all(not b <= enlarged for b in ending[v]):
            yield from visit(rest, enlarged)
    yield from visit(sorted(vertices), set())


def check(vertices, j, core, q, pairs, h, cap=None):
    extras = set(pairs)
    u = core | extras
    v = vertices-u
    n, _, marked = graph(vertices, j)
    nq = graph(core, q)[0]
    old = conflicts(vertices, j)
    hmarks = graph(v, {e for e in j if e <= v})[2]
    out = j | q
    cost = 0
    for i, (x, y) in pairs.items():
        out.add(edge(x, y))
        out.update(edge(i, z) for z in (n[x] | nq[y]))
        cost += sum(x in e for e in hmarks)
    assert len(graph(vertices, out)[2]) == len(marked)+cost
    assert old <= conflicts(vertices, out)
    stats = set()
    for s in selections(vertices, out):
        t = set(s)
        for i, (x, y) in pairs.items():
            if i in s and x not in s:
                t.remove(i)
                t.add(x)
        assert len(s) == len(t) and all(not b <= t for b in old)
        image = (core & t) | {pairs[i][1] for i in t & extras}
        assert len(image) == len(u & t) <= h
        assert all(not e <= image for e in q)
        if cap is not None:
            assert len(s) <= cap
        if any(n[y] & t for y in image-t):
            stats.add("blocked")
        stats.add((len(s-t), len(image-t)))
    return cost, stats


def mixed():
    core = set(range(5))
    q = {edge(j, (j+1) % 5) for j in core}
    pairs = {5: (7, 0), 6: (8, 2)}
    j = {edge(0, 9), edge(5, 10), edge(6, 11), edge(8, 12)}
    j.update(edge(*p) for p in combinations([7, 13, 14], 2))
    cost, stats = check(set(range(15)), j, core, q, pairs, 2)
    assert cost == 2 and {"blocked", (0, 2), (2, 0), (1, 1)} <= stats


def banks():
    # Full graph, h=p=1.  The first bank starts at 3, the second at 6.
    roots = set(range(3))
    vertices = set(range(20))
    j = {edge(a, b) for a in range(3, 6) for b in (6, 7)}
    removed = set()
    for i in roots:
        u, v, t, leaf = range(8+4*i, 12+4*i)
        j.update([edge(i, i+3), edge(t, leaf), edge(t, u), edge(t, v), edge(u, v)])
        removed.update([edge(i, u), edge(i, v)])
    g = j | removed
    assert len(graph(vertices, g)[2])-len(graph(vertices, j)[2]) == 6
    assert max(map(len, selections(vertices, g))) == 12
    counts = [0]*4
    for s in selections(vertices, j):
        k = len(roots & s)
        counts[k] = max(counts[k], len(s))
    assert counts == [12, 12, 13, 14]
    assert check(vertices, j, {0, 1}, {edge(0, 1)}, {2: (19, 0)}, 1, 12)[0] == 0


def placement():
    # Two independent positions on a pentagon. Reuse the actual lists.
    a = set(range(5))
    pos = [{4, 0, 1}, {1, 2, 3}]
    perms = list(permutations(range(5)))
    outcomes = set()
    for left in powers(a):
        for right in powers(a):
            bad = [(pos[0] if k in left else set()) |
                   (pos[1] if k in right else set()) for k in range(5)]
            ok = any(all(pi[k] not in bad[k] for k in a) for pi in perms)
            obstruction = any(len(k)+len(set.intersection(*(bad[i] for i in k))) > 5
                              for k in powers(a) if k)
            assert ok != obstruction
            if max(map(len, bad))+len(left | right) <= 5:
                assert ok
            outcomes.add(ok)
    assert outcomes == {True, False}


def swaps():
    # Sparse row intersections and forbidden positions. Check the local
    # decrease, with both edge and placement violations as targets.
    n = 11
    q = {edge(i, (i+1) % n) for i in range(n)}
    clashes = {edge(i, i+1) for i in range(0, n-1, 2)}
    bad = {(i, (i+j) % n) for i in range(n) for j in (0, 1)}
    assert 2+2+2*1*2+1 < n

    def errors(pi):
        return ({frozenset([k]) for k in range(n) if (k, pi[k]) in bad} |
                {e for e in clashes if frozenset(pi[k] for k in e) in q})

    for step in range(1, n):
        pi = [(step*i+step-1) % n for i in range(n)]
        while (before := errors(pi)):
            for target in before:
                u = min(target)
                for v in range(n):
                    attempt = pi.copy()
                    attempt[u], attempt[v] = attempt[v], attempt[u]
                    after = errors(attempt)
                    if after <= before-{target}:
                        break
                else:
                    raise AssertionError((pi, target))
            pi = attempt


if __name__ == "__main__":
    mixed()
    banks()
    placement()
    swaps()
    print("Simultaneous returns, marked cost, blocked virtual positions, banks, Hall and swap checks passed.")
