"""Actual output ranks and opposing omission records for ShoreAlternatives."""
from shared_relay_loss import edge, forbidden, induced, install, safe, subsets


def graph(edges):
    R = {}
    for a, b in edges.split():
        edge(R, a, b)
    return R


def tops(R):
    F = forbidden(R)
    sets = [S for S in subsets(R) if safe(F, S)]
    c = max(map(len, sets))
    return c, [T for T in sets if len(T) == c]


def passes(R, S, T):
    return all(R[v] & S and not R[v] & S & T for v in S & T)


def check(R, P, tree, X, Y):
    c, maxima = tops(R)
    assert all(T & set('XY') for T in maxima)
    assert len(tree) == len(P)-1
    assert all(safe(forbidden(R), S) and not S & P for S in tree+[X, Y])
    Z = X & Y
    families = []
    for S in (X, Y):
        records = []
        for D in subsets(Z):
            if any(E <= D for E in records):
                continue
            witnesses = [T for T in maxima if not T & P and passes(R, S-D, T)]
            if witnesses:
                assert all(D <= T for T in witnesses)
                records.append(D)
        families.append(records)
    ranks = {}
    for A in subsets(Z):
        out = install(induced(R, P), tree+[X-(Z-A), Y-A])
        edge(out, 'site'+str(len(tree)), 'site'+str(len(tree)+1))
        assert len(out) == len(R)+1
        rank, best = tops(out)
        ranks[frozenset(A)] = rank
        if rank > c:
            assert rank == c+1
            assert all(not any('site'+str(i) in T for i in range(len(tree)))
                       for T in best)
            assert any(D <= Z-A for D in families[0]) or any(
                D <= A for D in families[1])
    return c, families, ranks


def main():
    R = graph('XY aX bY ab au bv wa wb wu wv fu fv gu gv ta tb tf')
    X, Y = set('Xbuv'), set('Yauv')
    c, families, ranks = check(R, {'w'}, [], X, Y)
    assert tops(install(induced(R, {'w'}), [X, Y]))[0] == c+1
    assert ranks[frozenset('u')] == c == 5
    assert families == [[{'u'}], [{'v'}]]
    print('split', c, families, ranks)

    R = graph('XY wz ab cd')
    c, families, ranks = check(R, {'w'}, [], set('Xz'), set('Yz'))
    assert families == [[{'z'}], [{'z'}]]
    assert set(ranks.values()) == {c+1}
    print('opposing records', c, families)

    R = graph('XY 1a ab b3 2q')
    assert not safe(forbidden(R), set('abq'))
    tree = [set('aq'), set('bq')]
    c, families, ranks = check(R, set('123'), tree, {'X'}, {'Y'})
    assert families == [[], []] and max(ranks.values()) <= c
    print('separate tree rows', c, ranks)


if __name__ == '__main__':
    main()
