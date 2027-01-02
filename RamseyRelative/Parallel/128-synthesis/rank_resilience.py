"""Finite checks of RankResilience. Synthetic controls only."""
from itertools import combinations, product
from functools import lru_cache
from fractions import Fraction


def subsets(S):
    for i in range(len(S)+1):
        for t in combinations(sorted(S), i):
            yield frozenset(t)


def audit(n, edges):
    V = frozenset(range(n))
    N = {v: set() for v in V}
    for x, y in edges:
        N[x].add(y)
        N[y].add(x)

    @lru_cache(None)
    def conflicts(W):
        out = set()
        for x in W:
            for y in N[x] & W:
                tips = N[x] & N[y] & W
                if not tips:
                    out.add(frozenset((x, y)))
                for z in tips:
                    assert not N[z] & tips
                    out.add(frozenset((x, y, z)))
        return out

    def safe(W, T):
        return not any(f <= T for f in conflicts(W))

    @lru_cache(None)
    def top(W, S):
        return max((T for T in subsets(S) if safe(W, T)), key=len)

    counts = [0, 0, 0]
    choices = {}
    for r, intrinsic in product((1, 2), (False, True)):
        def base(S):
            return S if intrinsic else V

        def rank(S):
            return len(top(base(S), S))

        W = max(subsets(V), key=lambda S: (len(S)-r*rank(S), -len(S)))
        choices[r, intrinsic] = W
        # Independently check the nested sequence, including tie prices.
        S = V
        ratio = Fraction()
        while S:
            loss, Y = min(((Fraction(len(U), rank(S)-rank(S-U)), U)
                           for U in subsets(S) if rank(S-U) < rank(S)),
                          key=lambda item: item[0])
            assert loss >= ratio
            if ratio <= r < loss:
                assert len(V-S) <= r*(rank(V)-rank(S))
                assert all(r*(rank(S)-rank(S-U)) < len(U)
                           for U in subsets(S) if U)
            S = S-Y
            ratio = loss
        c = rank(W)
        assert len(V-W) <= r*(rank(V)-c)
        for Y in subsets(W):
            if not Y:
                continue
            T = top(base(W-Y), W-Y)
            assert r*(c-len(T)) < len(Y)
            for A in subsets(Y):
                if not safe(base(W), A):
                    continue
                lower = len(A)-(len(Y)-1)//r
                if lower <= 0:
                    continue
                menus = []
                for f in conflicts(base(W)):
                    if not f <= A | T:
                        continue
                    assert f & A and f & T
                    menus.append(list(product(f & A, f & T)))
                    if intrinsic and len(f & T) == 2:
                        x, y = f & T
                        assert N[x] & N[y] & (W-Y)
                        counts[1] += 1
                for projection in product(*menus):
                    # Direct matching check without using a cover oracle.
                    assert any(len({x for x, _ in M}) == len({y for _, y in M}) == lower
                               for M in combinations(projection, lower))
                    counts[0] += 1
                    counts[2] += any(len(m) > 1 for m in menus)
    return counts, sum(choices[r, True] != choices[r, False] for r in (1, 2))


def accumulated(t):
    # Distinct pairs in a common distant layer. Reverse returns coexist
    # even with edges between the exteriors of successive blocks.
    # Each block has a pentagon i,z,j,e,d and two joined near contacts.
    # Edge y_l x_(l+1) connects consecutive near pairs.
    for mask in product((0, 1, 2), repeat=t):
        exterior = {7*k+v+4 for k, v in enumerate(mask) if v}
        if any(7*k+6 in exterior and 7*k+12 in exterior for k in range(t-1)):
            continue
        S = set(exterior)
        for k in reversed(range(t)):
            b = 7*k
            S.add(b+2 if b+5 in S else b)
            assert not ({b, b+5} <= S or {b+2, b+6} <= S)
        assert len(S) == len(exterior)+t


if __name__ == "__main__":
    examples = [
        (7, [(i, j) for i, j in combinations(range(7), 2) if j-i not in (1, 6)]),
        (5, [(i, (i+1) % 5) for i in range(5)]),
        (6, [(i, j) for i, j in combinations(range(6), 2) if i//2 != j//2]),
        (7, [(0, 1), (0, 2), (1, 2), (1, 3), (0, 3), (2, 4),
             (3, 5), (4, 6), (5, 6)]),
        (8, [(i, (i+1) % 8) for i in range(8)]+[(0, 2), (2, 4), (4, 6), (6, 0)])
    ]
    results = [audit(*args) for args in examples]
    print("projections, surviving tip checks, multiple choices; differing optimizers", results)
    assert all(sum(c[i] for c, _ in results) for i in range(3))
    assert sum(v for _, v in results)
    accumulated(7)
