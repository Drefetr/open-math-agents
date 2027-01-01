"""Local exact checks for TipConflicts. No Ramsey table."""
from fractions import Fraction as F
from itertools import combinations
from random import Random

rng = Random(151)


def pairs(S):
    return set(combinations(sorted(S), 2))


def trial():
    # S lies in a triangle-free link. Outside vertices allow triangles
    # whose two inside vertices are charged to one controlled pair.
    S = set(range(9))
    X = S | {9, 10, 11}
    E = {(x, y) for x, y in sorted(pairs(X))
         if (y not in S or (x-y) % 2) and rng.random() < .65}
    triangles = [s for s in combinations(sorted(X), 3) if pairs(s) <= E]
    hard = {x for x in sorted(S) if rng.random() < .65}
    w = {x: F(rng.randint(0, 9), 3) for x in X}
    W = sum((w[x] for x in hard), F(0))
    s = rng.randint(1, 6)
    rate = F(1, rng.randint(2, 10))
    rest = hard.copy()
    classes = []
    while True:
        for x in sorted(rest):
            nbr = {y for y in rest if tuple(sorted((x,y))) in E}
            if sum(w[y] for y in nbr) > W/s:
                classes.append(nbr)
                rest -= nbr
                break
        else:
            break
    assert len(classes) <= s
    draws = [(1-rate, S-hard), (rate/2, rest)]
    draws.extend((rate/(2*s), c) for c in classes)
    draws.append((rate*(s-len(classes))/(2*s), set()))
    outcomes = [(p, {x: w[x] if x not in S else w[x]/p if x in keep else F(0)
                     for x in X}) for p, keep in draws if p]
    assert sum(p for p,_ in outcomes) == 1
    for x in X:
        assert sum(p*v[x] for p,v in outcomes) == w[x]
    reset = E & pairs(hard)
    assert sum(p*sum(v[x]*v[y] for x,y in reset)
               for p,v in outcomes) <= W*W/(rate*s)
    for x,y in E-reset:
        exp = sum(p*v[x]*v[y] for p,v in outcomes)
        discount = 1-rate if y in S else 1
        assert exp*discount <= w[x]*w[y]
        if y in S and ((x in hard) != (y in hard)):
            assert exp == 0
    for x,y,z in triangles:
        if pairs((x,y,z)) & reset:
            continue
        discount = 1-rate if y in S else 1
        assert discount*sum(p*v[x]*v[y]*v[z] for p,v in outcomes) <= w[x]*w[y]*w[z]

    # Arbitrary order of drops and removals in this list. The retirement
    # group stands for occurrences still present at retirement.
    heavy = {e for e in sorted(E & pairs(S)) if rng.random() < .7}
    live, marked, sparse = S.copy(), set(), set()
    for _ in range(rng.randrange(10)):
        x = rng.choice(sorted(live))
        if rng.randrange(2):
            marked.add(x)
        else:
            sparse.update(e for e in heavy & pairs(live) if x in e)
        live.remove(x)
    assert all(e in sparse or marked.intersection(e) or set(e) <= live for e in heavy)
    return len(reset), len(triangles)


def regression():
    # A late drop cannot see a hard neighbour already removed.
    live = {0, 1}
    live.remove(0)
    assert not pairs(live)
    assert {0, 1} - {0} == live
    # Two triangles share a user edge. Only the first tip is omitted by
    # the users. Charging the second tip after completion restores safety.
    forbidden = [{0, 1, 2}, {0, 1, 3}]
    def safe(S):
        return all(not (edge <= S) for edge in forbidden)
    assert safe({0, 1}) and safe({2, 3})
    assert not safe({0, 1, 3}) and safe({0, 1, 3}-{3})


if __name__ == "__main__":
    regression()
    counts = [trial() for _ in range(120)]
    print("PASS: exact lottery and peeling, reset edges and triangles:",
          tuple(map(sum, zip(*counts))))
