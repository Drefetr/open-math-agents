"""Direct checks for KernelDescent.md. Run with assertions enabled."""
from itertools import combinations
from boundary_gain import conflicts, points, subsets


def safe(v, bans):
    return [u for u in subsets(v) if not any(u & f == f for f in bans)]


def paths(pairs, demand):
    adj = {}
    for value, rows in [(True, pairs), (False, demand)]:
        for e, f in rows:
            for a, b in [(e, f), (f, e)]:
                adj.setdefault((a, value), set()).add((b, not value))

    def reaches(e, value):
        todo, seen = [(e, value)], set()
        while todo:
            u = todo.pop()
            if u == (e, not value):
                return True
            if u not in seen:
                seen.add(u)
                todo.extend(adj.get(u, ()))
        return False

    return any(reaches(e, True) and reaches(e, False) for e, _ in adj)


def check(v, graph, only=None):
    bans = conflicts(v, graph)
    triangles = [f for f in bans if f.bit_count() == 3]
    marks = sorted(graph.difference(bans))
    cuts = {frozenset(e for e in marks if e & a and e & ~a) for a in subsets(v)}
    cap = max(map(int.bit_count, safe(v, bans)))
    count = noncut = 0
    for mask in subsets((1 << len(marks))-1) if only is None else [only]:
        s = {e for i, e in enumerate(marks) if mask >> i & 1}
        if not s:
            continue
        rows = {t: tuple(sorted(e for e in s if e & t == e)) for t in triangles}
        if any(len(row) % 2 for row in rows.values()):
            continue
        count += 1
        noncut += s not in cuts
        f0 = graph - s
        base = conflicts(v, f0)
        pairs = {row for row in rows.values() if row}
        hard = {row for t, row in rows.items() if row and (row[0] ^ row[1]) not in base}
        excess = [u for u in safe(v, base) if u.bit_count() == cap+1]
        demand = {next(row for t, row in rows.items() if row and t & u == t)
                  for u in excess}
        assert demand <= hard
        traces = [{e for e in s if e & u == e} for u in excess]
        dominated = set()
        independent = []
        tests = [pairs, hard, demand]
        feasible = [False]*3
        for chosen in subsets(mask):
            keep = {e for i, e in enumerate(marks) if chosen >> i & 1}
            if any(e in keep and f in keep for e, f in pairs):
                continue
            independent.append(keep)
            near = {e for pair in pairs if keep.intersection(pair) for e in pair} - keep
            dominated.update(i for i, q in enumerate(traces) if q <= near)
            new = conflicts(v, f0 | keep)
            ok = [all(e in keep or f in keep for e, f in test) for test in tests]
            feasible = [a or b for a, b in zip(feasible, ok)]
            assert ok[1] == all(any(g & f == g for g in new) for f in bans)
            hits = all(keep & q for q in traces)
            assert hits == (max(map(int.bit_count, safe(v, new))) <= cap)
            assert not ok[2] or hits
        def can_hit(indices):
            return any(all(keep & traces[i] for i in indices) for keep in independent)
        assert can_hit(dominated) == can_hit(range(len(traces)))
        assert feasible == [not paths(pairs, d) for d in tests]
        if only is not None:
            return feasible
    return count, noncut


def ring():
    junctions = list(points(15))
    graph = set()
    for i, a in enumerate(junctions):
        b = junctions[(i+1) % 4]
        graph.update(map(sum, combinations((a, b, 16 << i), 2)))
    # Check one noncut support directly on the ring of four triangles.
    selected = {3, 17}
    assert all({e for e in graph if e & a and e & ~a} != selected for a in subsets(255))
    assert check(255, graph, sum(1 << sorted(graph).index(e) for e in selected))[0]


def wheel(n, extra):
    rim = [2 << i for i in range(n)]
    spokes = {1 | a for a in rim}
    graph = spokes.copy()
    for i, a in enumerate(rim):
        b = rim[(i+1) % n]
        graph.add(a | b)
        if extra:
            tip = 1 << (1+n+i)
            graph.update((a | tip, b | tip))
    mask = sum(1 << sorted(graph).index(e) for e in spokes)
    result = check((1 << (1+n*(1+extra)))-1, graph, mask)
    assert result[:2] == [False, not extra]


if __name__ == "__main__":
    v = 31
    edges = list(map(sum, combinations(points(v), 2)))
    total = noncuts = 0
    for mask in subsets((1 << len(edges))-1):
        graph = {e for i, e in enumerate(edges) if mask >> i & 1}
        if any(sum(e & a == e for e in graph) == 6 for a in (v ^ p for p in points(v))):
            continue
        n, k = check(v, graph)
        total += n
        noncuts += k
    print(total, "five-vertex nonzero supports,", noncuts, "noncuts")
    ring()
    wheel(5, False)
    wheel(7, False)
    wheel(5, True)
    print("noncut ring, wheel and supported rim tests passed")
