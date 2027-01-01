"""Finite tests for RowDiversity. No numeric Ramsey data needed."""
from fractions import Fraction
from itertools import combinations
from math import ceil
from random import Random

from seed_payment import conflicts, subsets


def safe(a, f):
    return not any(e <= a for e in f)


def rank(v, f):
    return max(len(a) for a in subsets(v) if safe(a, f))


def check(v, edges, rng):
    f = conflicts(v, edges)
    c = rank(v, f)
    rows = {x: frozenset().union(*(e-{x} for e in edges if x in e)) for x in v}
    classes = [frozenset(x for x in v if rows[x] == r) for r in set(rows.values())]
    assert sum(map(len, classes)) == len(v)
    lifts = 0
    for j in range(2, max(map(len, classes))+1):
        copies = {min(b): frozenset(sorted(b)[:j]) for b in classes if len(b) >= j}
        ground = frozenset(copies)
        fresh = conflicts(ground, edges)
        for s in subsets(ground):
            if safe(s, fresh):
                lifted = frozenset().union(*(copies[x] for x in s))
                assert safe(lifted, f) and len(lifted) == j*len(s) <= c
                lifts += 1
    partial = internal = 0
    for t in (1, 2, 3):
        seq = sorted(v)
        rng.shuffle(seq)
        groups = [frozenset(seq[i:i+t]) for i in range(0, len(v)-t+1, t)]
        blocks = []
        differences = 0
        for b in groups:
            rho = max(len(rows[x]^rows[min(b)]) for x in b)
            if len(rows[min(b)]) > 2*t*rho:
                assert set.intersection(*(set(rows[x]) for x in b))
                assert safe(b, f)
            if safe(b, f):
                blocks.append(b)
                internal += int(any(e <= b for e in edges))
                differences += sum(len(rows[x]^rows[min(b)]) for x in b)
        if not blocks:
            continue
        full, mixed = set(), set()
        for i, j in combinations(range(len(blocks)), 2):
            count = sum(len(rows[x]&blocks[j]) for x in blocks[i])
            if count == t*t:
                full.add(frozenset((i,j)))
            elif count:
                mixed.add(frozenset((i,j)))
        assert len(mixed) <= differences
        partial += len(mixed)
        for s in subsets(range(len(blocks))):
            if safe(s, full|mixed):
                union = frozenset().union(*(blocks[i] for i in s))
                assert safe(union, f) and t*len(s) <= c
        sample(len(blocks), t, c, full, mixed)
    return lifts, partial, internal


def sample(m, t, c, full, mixed):
    assert all(t*sum(x in e for e in full) <= c for x in range(m))
    p = min(Fraction(1), Fraction(m, 16*len(mixed))) if mixed else Fraction(1)
    # Conditional expectation gives a deterministic outcome without searching
    # over sampled subgraphs. Use the same penalty for every full edge.
    penalty = t/(4*p*c)
    def score(chosen, pending):
        def value(e):
            return p**len(e&pending) if e <= chosen|pending else 0
        return (len(chosen)+p*len(pending)-sum(map(value,mixed))
                -penalty*sum(map(value,full)))
    chosen, pending = set(), set(range(m))
    while pending:
        x = pending.pop()
        if score(chosen|{x},pending) >= score(chosen,pending):
            chosen.add(x)
    for e in mixed:
        if e <= chosen:
            chosen.remove(min(e))
    z = sum(e <= chosen for e in full)
    assert len(chosen)-penalty*z >= 13*p*m/16
    while len(chosen) > ceil(p*m/2):
        chosen.remove(max(chosen, key=lambda x: sum(x in e and e <= chosen for e in full)))
    assert len(chosen) >= p*m/2 and safe(chosen,mixed)
    assert sum(e <= chosen for e in full) <= 2*p*p*m*c/t


if __name__ == "__main__":
    rng = Random(151)
    v = frozenset(range(9))
    results = []
    for _ in range(60):
        edges = {frozenset(e) for e in combinations(v, 2) if rng.random() < .35}
        if not any(all(frozenset(e) in edges for e in combinations(b, 2))
                   for b in combinations(v, 4)):
            results.append(check(v, edges, rng))
    # An isolated triangle plus a complete tripartite component supplies
    # adjacent safe pairs and multiple levels of exact copies.
    parts = [{0}, {1}, {2}, {3,4}, {5,6}, {7,8}]
    edges = {frozenset((x,y)) for i,j in combinations(range(6),2) if i//3 == j//3
             for x in parts[i] for y in parts[j]}
    results.append(check(v, edges, rng))
    # Exercise nontrivial thinning with p < 1, pm > 2 and full edges.
    for m in (12, 30, 48):
        full = {frozenset((i,(i+1)%m)) for i in range(m)}
        sample(m, 3, 3*m, full, {frozenset((0,3)),frozenset((1,4))})
    counts = tuple(map(sum,zip(*results)))
    assert min(counts)>0
    print(len(results), "graphs. Lift checks, partial pairs, internally adjacent safe blocks:", *counts)
