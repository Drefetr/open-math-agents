"""Small exact regressions for OrientationGap, standard library only."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from random import Random


def subcube(faces, fixed):
    return [{i: v for i, v in face.items() if i not in fixed}
            for face in faces if all(fixed.get(i, v) == v for i, v in face.items())]


def holds(word, bits):
    return all(bits[i] == v for i, v in word.items())


def weight(word, probs):
    return prod((probs[i] if v else 1-probs[i] for i, v in word.items()), start=Q(1))


def completions(coords):
    return [dict(zip(coords, x)) for x in product(range(2), repeat=len(coords))]


def winner(faces, bits):
    hits = [a for a in faces if holds(a, bits)]
    assert len(hits) == 1
    return hits[0]


def support(faces):
    return set().union(*(set(a) for a in faces))


def agreement(faces, other, probs):
    independent = sum(weight(x, probs)*weight(y, probs)
                      for x, y in product(faces, other) if x.keys() & y.keys())
    common = Q(0)
    for bits in completions(sorted(support(faces) | support(other))):
        x, y = winner(faces, bits), winner(other, bits)
        if x.keys() & y.keys():
            common += weight(bits, probs)
    assert common == independent
    assert bool(common) == bool(support(faces) & support(other))


def groups(tables, bits, rng):
    # Retain identities even when different classes use the very same word.
    todo = list(range(len(tables)))
    rng.shuffle(todo)
    packs = []
    for i in todo.copy():
        f = support(tables[i])
        if len(f) < len(tables[i])-1:
            packs.append(([(i, a) for a in tables[i]], f))
            todo.remove(i)
    unmatched = []
    while todo:
        i = todo.pop()
        j = next((j for j in todo if support(tables[i]) & support(tables[j])), None)
        if j is None:
            unmatched.append(i)
            continue
        todo.remove(j)
        a, b = winner(tables[i], bits), winner(tables[j], bits)
        shared = a.keys() & b.keys()
        if not shared:
            continue
        f = min(shared)
        flip = bits | {f: 1-bits[f]}
        c, d = winner(tables[i], flip), winner(tables[j], flip)
        assert c != a and d != b and f in c and f in d
        packs.append(([(i, a), (i, c), (j, b), (j, d)], {f}))
    assert sum(len(tables[i])-1 for i in unmatched) <= len(bits)
    for n in range(1, len(packs)+1):
        for batch in combinations(packs, n):
            users = [u for pack, labels in batch for u in pack]
            paid = set().union(*(labels for pack, labels in batch))
            opposite = {f for f in bits if len({a[f] for i, a in users if f in a}) == 2}
            assert opposite <= paid
            assert len(users)-len({i for i, a in users})-len(paid) >= n
            for pack, labels in batch:
                for (i, x), (j, y) in combinations(pack, 2):
                    if i != j and not any(x[f] == y[f] for f in x.keys() & y.keys()):
                        assert any(x[f] != y[f] for f in x.keys() & y.keys())
    return len(packs)


def law(words, probs, p):
    # Overlaps and gaps allowed. Verify both absolute deviation and live laws.
    coords = list(probs)
    total = sum(weight(b, probs)*abs(sum(holds(x, b) for x in words)-1)
                for b in completions(coords))
    dev = Q(0)
    counts = [Q(0) for _ in words]
    joint = internal = Q(0)
    for draw in product((0, 1, 2), repeat=len(coords)):
        fixed = {i: v for i, v in zip(coords, draw) if v != 2}
        free = [i for i in coords if i not in fixed]
        mass = weight(fixed, probs)*p**len(free)*(1-p)**len(fixed)
        faces = subcube(words, fixed)
        dev += mass*sum(weight(b, probs)*abs(sum(holds(x, b) for x in faces)-1)
                        for b in completions(free))
        for j, x in enumerate(words):
            if subcube([x], fixed):
                counts[j] += mass
        if len(faces) == len(words):
            joint += mass
            if len(words) == 2 and words[0].keys() & words[1].keys() & set(free):
                internal += mass
    assert dev == total
    for x, z in zip(words, counts):
        assert z == prod(p+(1-p)*weight({i: v}, probs) for i, v in x.items())
    if len(words) == 2:
        a, b = words
        shared = a.keys() & b.keys()
        equal = {i for i in shared if a[i] == b[i]}
        beta = min(min(v, 1-v) for v in probs.values())
        expected = prod(counts)
        for i in shared:
            if i in equal:
                expected /= p+(1-p)*weight({i: a[i]}, probs)
            else:
                expected *= p/((p+(1-p)*probs[i])*(p+(1-p)*(1-probs[i])))
        assert expected == joint
        if shared == equal:
            assert internal <= joint*len(shared)*p/beta
        else:
            assert internal == joint


if __name__ == "__main__":
    rng = Random(151)
    probs = {0: Q(1, 3), 1: Q(3, 5), 2: Q(1, 2), 3: Q(2, 7)}
    def table(rows):
        return [{i: int(c) for i, c in enumerate(s) if c != '*'} for s in rows]
    a = table(["00*", "*10", "1*1", "011", "100"])
    assert not set.intersection(*(set(x) for x in a))  # no root query
    b = table(["01*", "1*0", "*01", "000", "111"])
    c = table(["0", "10", "110", "111"])
    d = completions([0, 3])
    e = table(["**0", "**10", "**11"])
    tables = [a, b, c, d, e, a, c, b]
    packs = 0
    for draw in product((0, 1, 2), repeat=4):
        fixed = {i: v for i, v in enumerate(draw) if v != 2}
        restricted = [subcube(t, fixed) for t in tables]
        for left, right in combinations(restricted[:5], 2):
            agreement(left, right, probs)
        for bits in completions([i for i in probs if i not in fixed]):
            packs += groups(restricted, bits, rng)
    for _ in range(40):
        words = [{i: rng.randrange(2) for i in probs if rng.randrange(3)}
                 for _ in range(rng.choice([2, 2, 5]))]
        law(words, probs, Q(1, 4))
    assert packs > 0
    print("81 restrictions, 810 partition comparisons, 40 biased laws and",
          packs, "simultaneous groups passed.")
