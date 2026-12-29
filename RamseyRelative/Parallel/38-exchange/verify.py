"""Replay cyclic.json in Python 3.10+ without trusting any solver or search log."""

import json
from itertools import combinations
from pathlib import Path

N = 42
C = 16
STEPS = (1, 2, 5, 6, 8, 12, 15, 17)
V = range(N)
FULL = (1 << N) - 1


def require(condition, message):
    if not condition:
        raise ValueError(message)


def distance(a, b):
    return min(abs(a - b), N - abs(a - b))


def mask(vertices):
    return sum(1 << v for v in vertices)


def bits(word):
    while word:
        bit = word & -word
        yield bit.bit_length() - 1
        word ^= bit


def rotate(t, i):
    return ((t << i) | (t >> (N - i))) & FULL


ADJ = tuple(mask(j for j in V if distance(i, j) in STEPS) for i in V)
EDGES = [(i, j) for i, j in combinations(V, 2) if distance(i, j) in STEPS]
TRIANGLES = [mask(q) for q in combinations(V, 3)
             if all(distance(i, j) in STEPS for i, j in combinations(q, 2))]


def geometry(red):
    codegrees = []
    for u, v in EDGES:
        common = ADJ[u] & ADJ[v]
        codegrees.append(common.bit_count())
        require(all(not ADJ[w] & common for w in bits(common)), "K4")
    require(min(codegrees) >= 3, "mark could disappear")
    for t in TRIANGLES:
        require({distance(i, j) in red for i, j in combinations(bits(t), 2)}
                == {True, False}, "monochromatic triangle")
    print("edges", len(EDGES), "triangles", len(TRIANGLES),
          "min codegree", min(codegrees), "signing OK")


def edits(witnesses):
    require(set(witnesses) == {str(d) for d in STEPS}, "deletion index")
    for d in range(1, N // 2 + 1):
        if d in STEPS:
            edge = 1 | (1 << d)
            s = int(witnesses[str(d)], 16)
            require(0 <= s <= FULL and s.bit_count() == C + 1
                    and s & edge == edge, "deletion witness")
            require(all(t & s != t or t & edge == edge for t in TRIANGLES),
                    "triangle survives erasure")
        else:
            common = ADJ[0] & ADJ[d]
            edges = [mask((u, v)) for u, v in EDGES
                     if (common >> u) & (common >> v) & 1]
            require(any(not a & b for a, b in combinations(edges, 2)),
                    "two disjoint edges needed")
    print("edit tests", len(STEPS), "edge lengths", N // 2 - len(STEPS),
          "nonedge lengths OK")


def through_zero(chosen, later, need):
    # Candidates extend chosen individually. Exhaust increasing prefixes.
    if need == 0:
        require(not later, "safe 17-set")
        yield chosen
        return
    while later.bit_count() >= need:
        bit = later & -later
        later ^= bit
        v = bit.bit_length() - 1
        rest = later
        for u in bits(ADJ[v] & chosen):
            rest &= ~(ADJ[u] & ADJ[v])
        yield from through_zero(chosen | bit, rest, need - 1)


def maxima(orbits):
    reps = [int(s, 16) for s in orbits]
    require(reps == sorted(set(reps)) and reps, "empty or repeated orbits")
    for t in reps:
        require(0 <= t <= FULL and t.bit_count() == C, "bad maximum size")
        require(t == min(rotate(t, i) for i in V), "noncanonical orbit")
        require(all(t & q != q for q in TRIANGLES), "triangle in maximum")
    tops = {rotate(t, i) for t in reps for i in V}
    # Independent upper bound and completeness check. No certificate pruning.
    direct = set(through_zero(1, FULL ^ 1, C - 1))
    require(direct == {s for s in tops if s & 1}, "missing or extra orbit")
    print("cap", C, "orbits", len(reps), "maxima", len(tops))
    return sorted(tops)


def rows(taken, later):
    # Include the empty row and all nonmaximal rows.
    yield taken
    while later:
        bit = later & -later
        later ^= bit
        v = bit.bit_length() - 1
        yield from rows(taken | bit, later & ~ADJ[v])


def check_rows(tops):
    avoid = [mask(i for i, t in enumerate(tops) if not t & (1 << v)) for v in V]
    print("distance maxima rows min_missed")
    for d in range(N // 2 + 1):
        deleted = 1 | (1 << d)
        live = avoid[0] & avoid[d]
        count = 0
        least = len(tops)
        for row in rows(0, FULL ^ deleted):
            missed = live
            for v in bits(row):
                missed &= avoid[v]
            require(missed, f"transversal at {d}, row {row:x}")
            count += 1
            least = min(least, missed.bit_count())
        print(d, live.bit_count(), count, least)


def replay():
    data = json.loads(Path(__file__).with_name("cyclic.json").read_text())
    require((data["order"], data["cap"], tuple(data["steps"])) == (N, C, STEPS),
            "wrong graph")
    red = set(data["red"])
    require(red == {2, 5, 8, 12}, "wrong signing")
    geometry(red)
    edits(data["erase"])
    check_rows(maxima(data["orbits"]))


if __name__ == "__main__":
    replay()
