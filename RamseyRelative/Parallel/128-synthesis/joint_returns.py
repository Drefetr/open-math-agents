"""Finite controls for JointReturns.md. No numerical Ramsey estimates."""
from fractions import Fraction
from itertools import combinations
from cut_rewiring import conflicts, edge, powers, safe
from matched_contacts import nb


def triangle(a, b, c):
    return {edge(a, b), edge(a, c), edge(b, c)}


def joint_lists():
    base, outside = {0, 1, 2}, set(range(3, 10))
    g = (triangle(0, 3, 4) | triangle(5, 6, 7) | triangle(1, 8, 9)
         | {edge(4, 5), edge(2, 9)})
    bad = conflicts(base | outside, g)
    for omitted in powers(base):
        kept = base-omitted
        x = {v for v in outside if not any(b <= kept | {v} for b in bad)}
        pairs = {b for b in bad if len(b) == 2 and b <= x}
        tips = {b-kept for b in bad if len(b) == 3 and len(b & kept) == 1
                and b-kept <= x}
        triples = {b for b in bad if len(b) == 3 and b <= x}
        for group in powers(x):
            joint = not any(b <= kept | group for b in bad)
            assert joint == (not any(b <= group for b in pairs | tips | triples))
        if not omitted:
            assert edge(3, 4) in tips and edge(4, 5) in pairs
            assert frozenset({5, 6, 7}) in triples and 9 not in x
        if omitted == {0}:
            assert edge(3, 4) not in tips | pairs and {3, 4} <= x
        # Check the separate counts used for pair and triangle degrees.
        a = max(len(s) for s in powers(x) if not any(e <= s for e in g))
        for v in x:
            assert sum(v in p for p in pairs | tips) <= a*(1+len(nb(g, v) & kept))
            assert 2*sum(v in b for b in triples) <= a*len(nb(g, v) & x)


def whole_groups():
    base = {0, 1}
    groups = [{2, 3, 4, 5}, {6, 7, 8, 9}]
    g = triangle(0, 2, 3) | triangle(1, 6, 7) | {edge(4, 8), edge(5, 9)}
    vertices = base | set.union(*groups)
    valid = set(safe(vertices, g))
    cap = max(map(len, valid))
    assert all((base-{i}) | block in valid for i, block in enumerate(groups))
    assert all(any(e <= block for e in g) for block in groups)
    p = Fraction(1, 2*cap)
    mean = Fraction()
    for picked in powers(range(len(groups))):
        prob = p**len(picked)*(1-p)**(len(groups)-len(picked))
        kept = set().union(*(groups[i] for i in picked))
        cross = [e for e in g if e <= kept and not any(e <= b for b in groups)]
        cleaned = kept-{min(e) for e in cross}
        assert (base-picked) | cleaned in valid
        assert len(kept)-len(cross) <= len(cleaned) <= cap-len(base)+len(picked)
        mean += prob*(len(kept)-len(cross))
    total = sum(map(len, groups))
    assert Fraction(3*total, 8*cap) <= mean <= cap-len(base)+Fraction(total, 8*cap)


def lost_support():
    # 0--1 loses its only tip. Centre 3 survives and may still use 1,4,5.
    g = triangle(0, 1, 2) | triangle(3, 4, 5) | {edge(1, 3), edge(2, 6)}
    vertices = set(range(7))
    seed, region = {6}, {0, 1, 4, 5}
    opening = seed | nb(g, 6)
    h = vertices-opening
    gh = {e for e in g if e <= h}
    assert region in safe(vertices, g) and region not in safe(h, gh)
    out = gh | {edge(7, v) for v in nb(g, 3) & region}
    bad = conflicts(h | {7}, out)
    assert conflicts(h, gh) <= bad
    assert edge(0, 1) in bad and edge(1, 7) in bad and frozenset({4, 5, 7}) in bad
    for chosen in safe(h | {7}, out):
        old = chosen & h
        assert seed | old in safe(vertices, g)
        if 7 in chosen:
            assert 1 not in old and not {4, 5} <= old


if __name__ == "__main__":
    joint_lists()
    whole_groups()
    lost_support()
    print("Joint lists, group sampling, frozen blockers and seed restoration passed.")
