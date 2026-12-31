"""Small exact controls for TemplateCeiling.md."""
from itertools import product, combinations
from collections import Counter
from cut_rewiring import edge, safe, conflicts
from shore_copies import neighbours


def check(triangle):
    v = set(range(4))
    g = {edge(i, i+1) for i in range(3)}
    if triangle:
        g.add(edge(0, 2))
    old = safe(v, g)
    cap = max(map(len, old))+1
    sites = set(range(4, 8))
    q = {edge(4, i) for i in [5, 6, 7]}
    block = {0}
    tests = Counter()
    mgf = []
    hits = Counter()
    for labels in product(sorted(v), repeat=4):
        lab = dict(zip(sorted(sites), labels))
        rows = {i: neighbours(g, lab[i]) for i in sites}
        shared = {i: rows[i] & set().union(*(rows[j] for j in neighbours(q, i)))
                  for i in sites}
        pay = {i for i in sites if lab[i] in block or shared[i] & block}
        tests['payment'] += len(pay)
        active = {i for i in sites if shared[i] & {0, 1}}
        mgf.append(2**len(active))
        hits.update(active)
        graph = g | q | {edge(i, x) for i in sites for x in rows[i]-shared[i]}
        bad = conflicts(v | sites, graph)
        assert conflicts(v, g) | q <= bad
        assert not any(all(edge(x, y) in graph for x, y in combinations(t, 2))
                       for t in combinations(v | sites, 4))
        L = max(sum(lab[i] in neighbours(g, x) | {x} for i in sites) for x in v)
        for t in combinations(v | sites, cap+1):
            t = set(t)
            if any(p <= t for p in bad):
                continue
            u, j = t & v, t & sites
            assert u in old and len(j) >= 2
            a = {i for i in j if u | {lab[i]} in old}
            for i in j-a:
                assert u & shared[i]
            distinct = set()
            for i in sorted(a):
                if lab[i] not in distinct and not neighbours(g, lab[i]) & distinct:
                    distinct.add(lab[i])
            assert len(distinct)*L >= len(a) and u | distinct in old
            tests['available' if 2*len(a) >= len(j) else 'blocked'] += 1
            if not pay & j:
                tests['after payment'] += 1
                assert not distinct & block
                assert all(not shared[i] & block for i in j-a)
    # Exact read-four moment inequality at lambda = 4 log 2.
    rhs = 1
    for i in sites:
        rhs *= len(mgf)+15*hits[i]
    assert sum(mgf)**4 <= rhs
    assert tests['payment'] <= len(mgf)*(1+12*len(neighbours(g, 0))**2/16)
    print("Triangle:", triangle, dict(tests))
    return tests


if __name__ == "__main__":
    t = check(False)+check(True)
    assert min(t[k] for k in ('available', 'blocked', 'after payment')) > 0
