"""Small finite checks for WeightedTemplate.md, with no asymptotic cutoff."""
from itertools import combinations, product
from fractions import Fraction
from math import exp, log
from cut_rewiring import edge, maxima, powers, safe


def records():
    # The two indices use the same site choices with different list lengths.
    rows = [([{0}, {1, 2}, {3}], [{0, 4}]),
            ([{1}, {3}, {4}], [{2}]),
            ([{0}, {1}, {2, 4}], [{1, 3}]),
            ([{2}, {3}, {4}], [{4}])]
    subsets = powers(set(range(5)))
    outcomes = set()
    for draw in product(range(len(rows)), repeat=4):
        fails = []
        for i, r in enumerate([3, 1]):
            lists = [rows[x][i] for x in draw]
            footprints = [set.union(*blocks) for blocks in lists]
            for bs, pts in zip(lists, footprints):
                assert len(bs) == r and len(pts) == sum(map(len, bs))
            cost = next(len(d) for d in subsets if all(d & b for bs in lists for b in bs))
            fails.append(cost < len(draw))
            if fails[-1]:
                used, count = set(), 0
                for pts in footprints:
                    if not used & pts:
                        used |= pts
                        count += 1
                assert count*r <= cost < len(draw)
                assert len(used) < 2*len(draw)
                assert all(used & pts for pts in footprints)
        outcomes.add(tuple(fails))
    assert (False, True) in outcomes and (True, True) in outcomes


def transfer():
    left, right, common = set(range(5)), set(range(5, 8)), {8, 9, 10}
    vertices = left | right | common
    graph = {edge(a, b) for a in left for b in right}
    cap, b = 8, 4
    z = {0, 1, 8}
    centres = [left | common, right | common]
    thresholds = [1, 3]
    tops = maxima(vertices, graph)
    assert set(tops) == set(map(frozenset, centres))
    assert len(z) <= b
    active = set()
    for u in safe(vertices-z, {e for e in graph if not e & z}):
        d = cap-len(u)
        if d >= b:
            continue
        for top in tops:
            if not u <= top:
                continue
            indices = [i for i, a in enumerate(centres)
                       if len(a | top) <= cap+len(a & z)-thresholds[i]]
            assert indices
            for i in indices:
                active.add(i)
                missing = len(centres[i]-z-u)
                assert missing <= d-thresholds[i]
                for virtual in range(missing+1):
                    for actual in range(b-virtual+1):
                        if virtual+actual > d:
                            assert actual > thresholds[i]
                            assert missing < actual+virtual
    assert active == {0, 1}


def hits():
    universe = set(range(12))
    banks = [universe-{i, i+1} for i in (0, 3, 6)]
    samples = list(map(set, combinations(universe, 5)))
    # Finite version with target two and expectation above four.
    for a in banks:
        mu = Fraction(5*len(a), len(universe))
        fail = Fraction(sum(len(a & z) < 2 for z in samples), len(samples))
        assert fail <= exp(-float(mu)*(1-2/float(mu))**2/2)
    assert any(all(len(a & z) >= 2 for a in banks) for z in samples)


def fractional():
    # Unequal depths with disjoint banks. The minimizing point equalizes
    # the two summands, so the induced distribution is uniform.
    tau = 0.2
    beta = 1-exp(-tau)
    a = [0, 1]
    banks = [{0, 1, 2}, {3, 4}]
    b = 2
    opt = (b+tau/beta)/2
    chosen = [opt/3]*3 + [(b-opt)/2]*2
    terms = [exp(-tau*d-beta*sum(chosen[v] for v in bank))
             for d, bank in zip(a, banks)]
    p = [t/sum(terms) for t in terms]
    h = -sum(w*log(w) for w in p)
    groups = list(map(set, combinations(range(5), b)))
    top = max(sum(w*len(bank & z) for w, bank in zip(p, banks)) for z in groups)
    assert abs(h-(tau*p[1]+beta*top+log(sum(terms)))) < 1e-12
    integral = min(sum(exp(-tau*(d+len(z & bank))) for d, bank in zip(a, banks))
                   for z in groups)
    assert sum(terms) >= integral-1e-12


if __name__ == "__main__":
    records()
    transfer()
    hits()
    fractional()
    print("Mixed record lengths, two cover thresholds common deletion and fractional pressure passed.")
