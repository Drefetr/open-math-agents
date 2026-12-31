"""Direct checks for JointWitnesses.md. Run with assertions enabled."""
from itertools import combinations, product
from cut_rewiring import conflicts, edge, powers


def triangle(a, b, c):
    return {edge(*p) for p in combinations((a, b, c), 2)}


def sub(h, w):
    return frozenset(f for f in h if f <= w)


def projections(h, w, v):
    a, d = w-v, v-w
    mixed = sub(h, w|v) - sub(h, w) - sub(h, v)
    rows = [[(x,y) for x in f & a for y in f & d] for f in mixed]
    assert all(rows)
    for choices in product(*rows):
        yield set(choices)


def check(v, g, require_relaxation=False, exterior=False):
    original = conflicts(v, g)
    sets = powers(v)
    bad = {s: sub(original, s) for s in sets}
    def rank(h):
        return max(len(s) for s in sets if not bad[s] & h)
    c = rank(original)
    h = set(original)
    for f in sorted(original, key=sorted):
        if len(f) == 3 and rank(h-{f}) == c:
            h.remove(f)
    if require_relaxation:
        assert any(bad[s] and not bad[s] & h for s in sets)
    triples = {f for f in h if len(f) == 3}
    joint = {}
    gains = {}
    for p in powers(triples):
        gain = gains[p] = rank(h-p) - c
        ws = [s for s in sets if len(s) == c+len(p) and bad[s] & h == p]
        assert (gain == len(p)) == bool(ws)
        if ws:
            joint[p] = ws
    assert all(frozenset([f]) in joint for f in triples)
    outcomes = [0, 0]
    robust = external = 0
    for p, ws in joint.items():
        if not p:
            continue
        for w in ws:
            for f in triples-p:
                for w2 in joint[frozenset([f])]:
                    a, d = w-w2, w2-w
                    for j in projections(h, w, w2):
                        for q in powers(p):
                            worst = 0
                            for l in product(*(e & a for e in p-q)):
                                keep = a-set(l)
                                # Direct Hall shortfall and corresponding cover.
                                for x in powers(d):
                                    ns = {t for t,y in j if y in x and t in keep}
                                    delta = len(x)-len(ns)
                                    assert delta <= 1
                                    if delta == 1:
                                        merged = (w-set(l)-ns) | x
                                        assert len(merged) == c+len(q)+1
                                        assert sub(h, merged) == q | {f}
                                    worst = max(worst, delta)
                            formula = max(len(x)-len(n)+sum(bool(e & n) for e in p-q)
                                          for x in powers(d)
                                          for n in [{t for t,y in j if y in x}])
                            assert formula == worst
                            outcomes[worst] += 1
            for y in powers(v-w):
                if any(len(e) == 2 for e in bad[y] & h):
                    continue
                for j in projections(h, w, y):
                    for x in powers(y):
                        n = {t for t,z in j if z in x}
                        untouched = frozenset(e for e in p if not e & n)
                        r = len(n)-len(p)+len(untouched)
                        old = untouched | (bad[x] & h)
                        external += bool(bad[x] & h)
                        assert len(x) <= r+gains[old]-len(untouched)
                        if len(x) == r+len(old)-len(untouched):
                            assert (w-n) | x in joint[old]
                        robust += 1
            for x in powers(w):
                o = {z for z in v-w if not any(edge(z,t) in g for t in w-x)}
                assert max(len(y) for y in powers(o) if not bad[y] & h) <= (
                    len(x)-sum(bool(e & x) for e in p))
    print("cap", c, "maximum joint size", max(map(len, joint)),
          "match/merge", outcomes, "robust Hall comparisons", robust)
    assert not exterior or external
    print(external, "tests with exterior triangles")
    return outcomes


if __name__ == "__main__":
    # Two triangles sharing an edge. The tips are joined by a bare path.
    # A disjoint triangle allows joint witnesses with either one.
    diamond = triangle(0,1,2) | triangle(0,1,3)
    graph = diamond | {edge(2,4), edge(4,5), edge(5,3)} | triangle(6,7,8)
    assert all(check(frozenset(range(9)), graph))
    check(frozenset(range(4)), diamond, True)
    check(frozenset(range(9)), set().union(*(triangle(i,i+1,i+2) for i in (0,3,6))))
    # A star with one distinct leaf joined to each triangle vertex.
    # All leaves form a top disjoint from the entire triangle.
    star = {edge(i+3, 6) for i in range(3)} | {edge(i, i+3) for i in range(3)}
    check(frozenset(range(10)), triangle(0,1,2) | star | triangle(7,8,9), exterior=True)
