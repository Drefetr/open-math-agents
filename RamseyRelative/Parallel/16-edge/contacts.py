"""Local finite input for Contacts.md, independent of the global host.
Enumerate at most five marked contacts of a link. A contact type gives
its sign here and its signs (-1 if absent) at the opposite two links,
ordered by the sign in which the respective link edge is missing.
"""
from itertools import combinations, combinations_with_replacement, product

assert __debug__
SIGNS = (0, 1)
TYPES = [(s, a, b) for s, a, b in product(SIGNS, (-1, 0, 1), (-1, 0, 1))
         if not (s == a == 1 or s == b == 0)]
FOUR = ((0, 0, -1), (0, 1, -1), (1, -1, 0), (1, -1, 1))


def profiles(n):
    for p in combinations_with_replacement(TYPES, n):
        # The original cover on either sign cannot be outside.
        if all(any(t[0] == t[s+1] == s for t in p) for s in SIGNS):
            yield p


def patterns(p):
    vertices = range(len(p))
    possible = {}
    for i, j in combinations(vertices, 2):
        if any(p[i][k] >= 0 and p[j][k] >= 0 for k in (1, 2)):
            continue
        possible[i, j] = [-1] + [s for s in SIGNS if p[i][0] != s or p[j][0] != s]
    triangles = [list(combinations(triple, 2)) for triple in combinations(vertices, 3)]
    for assignment in product(*possible.values()):
        edges = {ij: t for ij, t in zip(possible, assignment) if t >= 0}
        if any(all(pair in edges for pair in triple) for triple in triangles):
            continue
        def is_cover(S, s):
            for (i, j), t in edges.items():
                if t == s and i in S and j in S:
                    return False
                if t != s and i not in S and j not in S:
                    return False
            return True
        def outside_exists(s):
            out = [i for i in vertices if s not in p[i][1:]]
            return any(is_cover(S, s) for k in range(len(out)+1) for S in combinations(out, k))
        if not any(outside_exists(s) for s in SIGNS):
            yield [[S for k in range(len(p)+1) for S in combinations(vertices, k)
                    if is_cover(S, s)] for s in SIGNS]


def compatible_with_two_fours(p):
    return all(sorted((t[0], t[k+1]) for t in p if t[k+1] >= 0) == [(0, k), (1, k)]
               for k in SIGNS)


if __name__ == '__main__':
    for n in range(5):
        survivors = [(p, opts) for p in profiles(n) for opts in patterns(p)]
        assert {p for p, _ in survivors} == ({FOUR} if n == 4 else set())
        print('marked', n, 'profiles', len({p for p, _ in survivors}), 'patterns', len(survivors))
        for p, opts in survivors:
            for s in SIGNS:
                retained = tuple(i for i, t in enumerate(p) if t[2-s] >= 0)
                assert retained in opts[s]
                assert all((i in retained) == (t[0] != s) for i, t in enumerate(p))
        assert not compatible_with_two_fours(FOUR)
    survivors = [(p, opts) for p in profiles(5) if compatible_with_two_fours(p)
                 for opts in patterns(p)]
    assert survivors
    for p, opts in survivors:
        assert all(-1 in t[1:] for t in p)
        assert sum(t[1:] == (-1, -1) for t in p) == 1
        for s in SIGNS:
            missing = tuple(i for i, t in enumerate(p) if t[s+1] >= 0)
            assert missing in opts[s]
    print('five opposite two fours profiles', len({p for p, _ in survivors}), 'patterns', len(survivors))
