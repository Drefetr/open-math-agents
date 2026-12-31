"""Finite checks for ConditionalDepth.md. Run with assertions enabled."""
from fractions import Fraction
from itertools import combinations
from math import comb
from cut_rewiring import edge, safe, powers, conflicts
from conditional_copies import test as output_rank


def tail(n, s, m, h):
    return Fraction(sum(comb(s, i)*comb(n-s, m-i)
                        for i in range(h, m+1)), comb(n, m))


def check(n, edges, y, x, d):
    v = set(range(n))
    c = max(map(len, safe(v, edges)))
    h = v-y
    eh = {z for z in edges if z <= h}
    p = {u for u in h-x if any(edge(u,i) in eh for i in x)}
    r = h-x-d-p
    m = n-len(r)+1
    assert m <= len(r)
    ss = safe(h, eh)
    maxima = [s for s in ss if x <= s and not any(s < z for z in ss)]
    depth = {s:c-len(s-d-x) for s in maxima}
    sr = safe(r, {z for z in eh if z <= r})
    samples = list(map(frozenset, combinations(r,m)))
    failures = set()
    for sample in samples:
        rank = output_rank(v, edges, y, x, d|p, {i:1 for i in sample})
        if rank <= c:
            continue
        failures.add(sample)
        for u in sr:
            if len(u)+len(sample & u) <= c:
                continue
            ext = [s for s in maxima if u <= s]
            assert ext and all(len(s & sample) > depth[s] for s in ext)
    best = Fraction(1)
    for b in range(c+1):
        for radius in (0, 1, 2):
            events = {i for i in samples if any(len(s & i)>b for s in ss)}
            bound = Fraction(len(events),len(samples))
            for t in set(depth.values()):
                if t >= b:
                    continue
                z = min(radius,t)
                reps = []
                for s in maxima:
                    if depth[s]==t and all(len((s & r)^f)>z for f in reps):
                        reps.append(s & r)
                for f in reps:
                    events.update(i for i in samples if len(f & i)>t-z)
                bound += len(reps)*tail(len(r),min(len(r),c-t),m,t+1-z)
            assert failures <= events and Fraction(len(events),len(samples)) <= bound
            best = min(best,bound)
    return best, len(failures),len(samples)


def frozen_exchange():
    # One used point supports a triangle edge of the frozen base.
    v = set(range(8))
    e = {edge(0,1),edge(0,2),edge(1,2),edge(1,3),edge(0,4),edge(5,6)}
    d, x = {2}, {7}
    ss = safe(v,e)
    base = frozenset({0,1,5,7})
    assert base in ss and base not in safe(v-d,{a for a in e if a <= v-d})
    labels = {3:1,4:0,6:5}
    assert len(base-x)==max(len(s-d-x) for s in ss if x<=s)
    for b in powers(set(labels)):
        kept = base-{labels[i] for i in b}
        extensions = [s for s in ss if kept|b <= s and not any(s<t for t in ss)]
        assert extensions
        assert all(s & base == kept and s & labels.keys()==b for s in extensions)
        assert all((2 in s) == bool(b & {3,4}) for s in extensions)


if __name__ == "__main__":
    cycle = {edge(i,(i+1)%5) for i in range(5)}
    assert check(6,cycle,set(),{5},set()) == (Fraction(1,2),5,10)
    graph = cycle | {edge(0,5),edge(1,5),edge(2,6),edge(3,6)}
    assert edge(0,1) not in conflicts(set(range(9)),graph)
    assert check(9,graph,{5},{8},{6}) == (Fraction(3,5),0,15)
    assert check(10,graph,{5},{8},{6}) == (Fraction(6,7),5,35)
    frozen_exchange()
    print("Depth events, actual gains, lost tips and frozen exchanges passed.")
