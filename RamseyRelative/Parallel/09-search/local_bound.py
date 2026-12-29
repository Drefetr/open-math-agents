"""Necessary local conditions under independent outside blockage everywhere.

Normalize w's opposite neighbours as c[0], c[1] with wc[i] of colour
1-i. The triples (wx, c[0]x, c[1]x) use -1 for absence. An external
triangle can mark wx, so we allow contacts with no local triangle.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product

SIGNS = (0, 1)
ABSENT = -1
TYPES = tuple((s, c, d) for s, c, d in product(SIGNS, (-1, 0, 1), (-1, 0, 1))
              if not (s == c == 1 or s == d == 0))


def cover_exists(profile, edges, sign):
    """Can independent contacts outside both c rows cover all opposite edges?"""
    available = [i for i, t in enumerate(profile) if sign not in t[1:]]
    for bits in product((False, True), repeat=len(available)):
        chosen = {i for i, b in zip(available, bits) if b}
        if all(not (i in chosen and j in chosen) if colour == sign
               else i in chosen or j in chosen for i, j, colour in edges):
            return True
    return False


def patterns(profile):
    """Enumerate coloured graphs in the marked exterior neighbourhood of w."""
    pairs, choices = [], []
    for i, j in combinations(range(len(profile)), 2):
        x, y = profile[i], profile[j]
        if any(x[k] != ABSENT and y[k] != ABSENT for k in (1, 2)):
            continue  # w, c[k-1], i, j would be a K4
        pairs.append((i, j))
        choices.append([ABSENT] + [s for s in SIGNS if not x[0] == y[0] == s])
    for colours in product(*choices):
        edges = [(i, j, s) for (i, j), s in zip(pairs, colours) if s != ABSENT]
        present = {(i, j) for i, j, _ in edges}
        if any((i, j) in present and (i, k) in present and (j, k) in present
               for i, j, k in combinations(range(len(profile)), 3)):
            continue  # neighbourhoods are triangle-free
        if not any(cover_exists(profile, edges, s) for s in SIGNS):
            yield edges


def count(n, two_fours=False):
    survivors = Counter()
    for profile in combinations_with_replacement(TYPES, n):
        # Without this centre, w's entire row is outside the c shore.
        if not all(any(t[0] == t[s+1] == s for t in profile) for s in SIGNS):
            continue
        if two_fours:
            # Each c[s] has the unique four-contact profile below. On
            # c[s]w both its spokes have colour s, and w's have colours 0,1.
            if not all(sorted((t[0], t[s+1]) for t in profile if t[s+1] != ABSENT)
                       == [(0, s), (1, s)] for s in SIGNS):
                continue
        for _ in patterns(profile):
            survivors[profile] += 1
    return survivors


FOUR = ((0, 0, -1), (0, 1, -1), (1, -1, 0), (1, -1, 1))
FIVE = tuple(tuple(sorted([(s, -1, -1), (0, -1, 1), (0, 0, -1),
                           (1, -1, 1), (1, 0, -1)])) for s in SIGNS)


def equality_control():
    """One simultaneous local model, without a cap or actual top claims."""
    # Links 0,1 versus 2,3. Each pair has a centre and a mixed point.
    edges = {}

    def add(i, j, s):
        assert i != j and (i, j) not in edges
        edges[i, j] = edges[j, i] = s

    for i, j in product(SIGNS, repeat=2):
        k = i ^ j
        add(i, 2+j, 1-k)
        for mixed in SIGNS:
            x = 4 + 4*i + 2*j + mixed
            add(i, x, k)
            add(2+j, x, k ^ mixed)
    for i in SIGNS:
        h0, h1 = (4 + 4*i + 2*(i ^ k) for k in SIGNS)
        add(h0, h1+1, 1)
        add(h0+1, h1, 0)
    for j in SIGNS:
        h0, h1 = (4 + 4*(j ^ k) + 2*j for k in SIGNS)
        add(2+j, 12+j, 0)
        add(12+j, h1, 0)
        add(12+j, h0+1, 1)
        add(h0+1, h1+1, 0)
        add(h0, h1, 1)

    for tri in combinations(range(14), 3):
        if all(pair in edges for pair in combinations(tri, 2)):
            assert len({edges[pair] for pair in combinations(tri, 2)}) == 2
            assert not any(all((x, y) in edges for x in tri) for y in range(14))
    for w in range(4):
        c = sorted((u for u in range(4) if (w, u) in edges),
                   key=lambda u: 1 - edges[w, u])
        labels = [x for x in range(4, 14) if (w, x) in edges]
        profile = [(edges[w, x], *(edges.get((u, x), ABSENT) for u in c))
                   for x in labels]
        graph = [(i, j, edges[x, y]) for (i, x), (j, y)
                 in combinations(enumerate(labels), 2) if (x, y) in edges]
        assert len(profile) == 4 + (w >= 2)
        assert graph in patterns(profile)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    for n in range(5):
        results = count(n)
        assert results == ({FOUR: 13} if n == 4 else {})
        print('contacts, profiles, labelled edge patterns', n, len(results), results.total())
    results = count(5, two_fours=True)
    assert results == {p: 2 for p in FIVE}
    print('with opposite shore 4 4', 5, len(results), results.total())
    equality_control()
    print('simultaneous local model 4 4 5 5 OK (no cap claim)')
