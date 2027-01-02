"""Check conditional ranks, simultaneous distance constraints and cycle controls."""
from itertools import combinations, product
from random import Random
from repeated_opening import links, safe


def subsets(X):
    for r in range(len(X)+1):
        for t in combinations(X, r):
            yield frozenset(t)


def adj(V, E):
    N = {i: set() for i in V}
    for i, j in E:
        N[i].add(j)
        N[j].add(i)
    return N


def internal(X, E):
    return any(i in X and j in X for i, j in E)


def placement(n, old, Q):
    V = range(n)
    A, B = adj(V, old), adj(V, Q)
    tests = [(i, j, 1) for i, j in Q]
    tests += [(i, j, 2) for i, j in combinations(V, 2) if B[i] & B[j]]
    pi = list(V)

    def score():
        total = 0
        for i, j, kind in tests:
            x, y = pi[i], pi[j]
            total += int(y in A[x] or (kind == 1 and bool(A[x] & A[y])))
        return total

    before = score()
    while score():
        current = score()
        for i, j in combinations(V, 2):
            pi[i], pi[j] = pi[j], pi[i]
            if score() < current:
                break
            pi[i], pi[j] = pi[j], pi[i]
        else:
            raise AssertionError("no improving swap")
    new = [(pi[i], pi[j]) for i, j in Q]
    F = links(old+new, set(V))
    assert all(not F[frozenset(e)] for e in new)
    return before


def exact():
    rng = Random(151)
    V = set(range(9))
    U = set(range(4))
    Q = [(0, 1), (1, 2), (2, 3)]
    cases = 0
    for _ in range(100):
        old = []
        for e in rng.sample(list(combinations(V, 2)), 23):
            if e in Q:
                continue
            F = links(old+[e]+Q, V)
            if any(F[frozenset(q)] for q in Q):
                continue
            # Every common-neighbour set must be independent.
            if not any(internal(S, old+[e]) for S in F.values()):
                old.append(e)
        H, F = links(old, V), links(old+Q, V)
        direct = max(len(X) for X in subsets(V) if safe(X, F))
        best = 0
        for S in subsets(V-U):
            if not safe(S, H):
                continue
            A = {x for x in U if safe(S | {x}, H)}
            pairs = Q + [(x, y) for x, y in combinations(A, 2)
                         if (L := H.get(frozenset((x, y)))) is not None
                         and (not L or S & L)]
            def allowed(I):
                return not internal(I, pairs) and all(not (I & L) for e,L in H.items() if e <= I)
            best = max(best, len(S)+max(len(I) for I in subsets(A) if allowed(I)))
            cases += 1
        assert best == direct
    print("Conditional rank on 100 hosts, exterior cases:", cases)


def cycle(h):
    n = 10*h
    edges = [(i, (i+1) % n) for i in range(n)]
    U = set(range(0, n, 5))
    V = {i+2 for i in U}
    def paths(forbidden):
        # Dynamic maximum independent set with the first bit fixed.
        ans = 0
        for first in range(2):
            if first and 0 in forbidden:
                continue
            dp = {first: first}
            for i in range(1, n):
                dp = {x: max(v+x for y,v in dp.items() if not x*y)
                      for x in range(2) if (not x or 0 in dp) and not (x and (i in forbidden or (i == n-1 and first)))}
            ans = max(ans, *dp.values())
        return ans
    assert paths(set()) == 5*h
    assert paths(U) == paths(V) == paths(U | V) == 4*h
    assert not internal(U | V, edges)


def clashes(h):
    p = h*h
    rows = {(i,j): {(i,j,k) for k in range(h)} for i in range(h) for j in range(h)}
    hubs = {}
    for i in range(h):
        for k in range(i,h):
            hubs[i,k] = {(i,j,k) for j in range(h)} | {(k,j,i) for j in range(h)}
    labels = {x: z for z,A in hubs.items() for x in A}
    assert len(labels) == p*h and max(map(len,hubs.values())) == 2*h
    images = [{labels[x] for x in X} for X in rows.values()]
    assert all(A & B for A,B in combinations(images,2))


def small_output():
    # Five 10-cycles without the optional cross-row obstructions.
    # Install a 5-cycle on each parity of the ten designated points.
    cyc = [(i, (i+1) % 5) for i in range(5)]
    values = {}
    for A in subsets(range(10)):
        if internal(A, [(i,(i+1)%10) for i in range(10)]):
            continue
        state = (int(0 in A), int(5 in A))
        values[state] = max(values.get(state, 0), len(A))
    best = 0
    for state in product(values, repeat=5):
        if all(not internal({i for i in range(5) if state[i][k]}, cyc) for k in (0,1)):
            best = max(best, sum(values[v] for v in state))
    # Four extra vertices. Their branch hits the upper bound without U.
    assert best <= 24 == 4 + 5*4


if __name__ == "__main__":
    exact()
    for h in (1, 2, 7, 31):
        cycle(h)
    for h in (2, 5, 12):
        clashes(h)
    small_output()
    n = 80
    old = [(i, (i+1)%n) for i in range(n)]
    assert placement(n, old, old) > 0
    assert placement(n, old, [(i, (i+2)%n) for i in range(n)]) > 0
    print("Simultaneous swaps, cycle ranks and row clashes passed.")
