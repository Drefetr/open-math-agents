"""Direct checks for Structure.md using the 22-vertex Search host."""
from itertools import combinations_with_replacement
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'Blockage'))
from search import BARE, E, LINK, P, W, p, v, mask, selected
from lift import adjacency, enumerate_independent, independent


def side(c):
    return (BARE - {(p, v)}) | selected(c, LINK)


def bits(u):
    while u:
        z = u & -u
        yield z.bit_length() - 1
        u -= z


def edge(a, b):
    return tuple(sorted((a, b)))


def check_pair(g, sets, a, b, cap):
    # Check a nonadjacent repair on the graph after the edit.
    assert independent(g, a) and independent(g, b)
    assert all(s.bit_count() + int(not s & a) + int(not s & b) <= cap
               for s in sets)


def check_base(c):
    k = side(c)
    g = adjacency(22, k)
    e = mask(E)
    ground = (1 << p) - 1
    old = list(enumerate_independent(g, ground | 1 << p))
    assert max(map(int.bit_count, old)) == 7
    off = [s for s in old if not s >> p & 1]
    tops = [s for s in old if s.bit_count() == 7]
    assert all(any(not t & s for t in tops) for s in off)
    full = [s for s in off if s.bit_count() == 7]
    near = [s for s in off if s.bit_count() == 6]
    assert all(t & e and t & 3 and t & 12 for t in full)
    candidates = [s for s in off if all(s & t for t in full)]
    # Keep a bit for each near set missed by the given candidate.
    miss = {s: sum(1 << j for j, t in enumerate(near) if not s & t)
            for s in candidates}
    feasible = {}
    for s, t in combinations_with_replacement(candidates, 2):
        f = (s | t) & e
        if f in feasible or miss[s] & miss[t] or any(not u & (e ^ f) for u in full):
            continue
        feasible[f] = (s, t)
    critical = set()
    opt = min(map(int.bit_count, feasible))
    assert opt == 1
    # Independently test all 64 masks, including edits unused in the output.
    legal = repaired = 0
    for i in range(1 << len(E)):
        f = mask(E[j] for j in bits(i))
        g2 = adjacency(22, k - {edge(x, p) for x in bits(f)})
        ind = list(enumerate_independent(g2, ground | 1 << p))
        ok = max(map(int.bit_count, ind)) <= 7
        assert ok == all(t & (e ^ f) for t in full)
        if not ok:
            if f.bit_count() == 1:
                critical.update(bits(f))
            continue
        legal += 1
        top = [s for s in ind if s.bit_count() == 7]
        near2 = [s for s in ind if s.bit_count() == 6]
        stars = [s for s in ind if all(t & s for t in top)]
        assert all(s >> p & 1 for s in stars)
        actual = any(all(t & (a | b) for t in near2)
                     for a, b in combinations_with_replacement(stars, 2))
        predicted = next((st for h, st in feasible.items() if h & f == h), None)
        assert actual == (predicted is not None)
        if predicted is not None:
            repaired += 1
            s, t = predicted
            check_pair(g2, ind, s | 1 << p, t | 1 << p, 7)
    rows = []
    for w in W:
        row = g[w] & mask(P)
        f = row & e
        if any(not t & (e ^ f) for t in full):
            continue
        own = 3 if w < 2 else 12
        other = 15 ^ own
        g2 = adjacency(22, k - {edge(x, p) for x in bits(f)})
        ind = list(enumerate_independent(g2, ground | 1 << p))
        check_pair(g2, ind, (1 << p) | own, (1 << p) | other | row, 7)
        rows.append(w)
    print('Sign, legal masks, repaired masks, minimum, critical guards, usable rows',
          c, legal, repaired, opt, sorted(critical), rows)
    return critical


def substitute(k, g):
    # x keeps g's label. y is the other clone. The induced gadget is x-a-b-y.
    x, y, a, b = g, 22, 23, 24
    ng = [j if i == g else i for i, j in k if g in (i, j)]
    return (k | {edge(y, i) for i in ng} | {(x, a), (a, b), (y, b)})


def check_lifts(c, critical):
    legal = blocked = inherited = 0
    k = side(c)
    ground = ((1 << 25) - 1) ^ (1 << v)
    for g in E:
        k2 = substitute(k, g)
        g2 = adjacency(25, k2)
        assert all(independent(g2, r) for r in g2)
        guards = mask(E) | 1 << 22
        assert independent(g2, guards) and guards.bit_count() == 7
        ind = list(enumerate_independent(g2, ground))
        oldtop = [s for s in ind if s.bit_count() == 8]
        assert oldtop and max(map(int.bit_count, ind)) == 8
        assert all(any(not s & t for t in oldtop) for s in ind if not s >> p & 1)
        for x, z, other in ((g, 23, 24), (22, 24, 23)):
            g3 = adjacency(25, k2 - {edge(p, x)})
            ind3 = list(enumerate_independent(g3, ground))
            cap = max(map(int.bit_count, ind3))
            assert cap == 8 + int(g in critical)
            if g in critical:
                blocked += 1
            else:
                legal += 1
                shore = 3 if not g3[x] & 3 else 12
                check_pair(g3, ind3, (1 << p) | shore | 1 << x | 1 << other,
                           (1 << p) | (15 ^ shore) | 1 << z, 8)
            for w in bits(g2[x] & 15):
                g4 = adjacency(25, k2 - {edge(w, x)})
                # Every old 8-set still constrains the edited stars.
                for s in enumerate_independent(g4, ground ^ 1 << p):
                    assert any(not s & t for t in oldtop)
                inherited += 1
    print('Sign, repaired p edits, overflows, protected W edits',
          c, legal, blocked, inherited)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for sign in (6, 9):
        check_lifts(sign, check_base(sign))
