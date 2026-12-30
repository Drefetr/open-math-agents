"""Run python -B saturation.py. Small abstract checks for sections 18-21."""
from itertools import combinations
from protected import edge, independent, mask, members
from check import subsets
from paths import closure, neighbours


def escapes(L, E, row):
    # Can E coexist with a site on row? E is already intrinsically safe.
    for v in members(row & E):
        if not L[v] & row or L[v] & E & row:
            return False
    return True


def grow(L, F, tops):
    n = len(L)
    X = F
    origins = {i: [] for i in members(F)}
    history = []
    for _ in range(n+1):
        Y = neighbours(L, X)
        U = ((1<<n)-1) ^ Y
        E = next((e for e in tops if escapes(L, e, U)), None)
        if E is None:
            return None
        assert E not in history and not E & X
        history.append(E)
        b = next(v for v in members(Y & E) if L[v] & E)
        a = next(members(L[b] & X))
        c = next(members(L[b] & E))
        step = origins[a]+[(a,b,None), (b,c,E)]
        if Y & mask(c):
            d = next(members(L[c] & X))
            walk = step + [(c,d,None)] + [(v,u,e) for u,v,e in origins[d][::-1]]
            assert mask(walk[0][0]) & F and mask(walk[-1][1]) & F
            assert len(walk)%2 == 1
            for i,(u,v,e) in enumerate(walk):
                assert L[u] & mask(v) and (i==0 or walk[i-1][1]==u)
                if i%2:
                    assert e in history and e & mask(u,v)==mask(u,v)
                else:
                    assert e is None
            return walk
        X |= mask(c)
        origins[c] = step
        assert independent(L,X)
    raise AssertionError("growth failed to stop")


def run():
    n = 5
    V = (1<<n)-1
    pairs = list(combinations(range(n),2))
    checks = blocked = 0
    for code in range(1<<len(pairs)):
        L = [0]*n
        for i,(u,v) in enumerate(pairs):
            if code>>i & 1:
                edge(L,u,v)
        if not all(independent(L,row) for row in L):
            continue
        es = [p for i,p in enumerate(pairs) if code>>i & 1]
        for live in range(1<<len(es)):
            M = [0]*n
            for i,(u,v) in enumerate(es):
                if live>>i & 1:
                    edge(M,u,v)
            for F in (mask(0), mask(0,1)):
                if not independent(L,F):
                    continue
                # Extremal abstract family of all singleton and pair obstructions.
                tops = [mask(v) for v in members(F)]
                tops += [mask(u,v) for i,(u,v) in enumerate(es)
                         if live>>i & 1 and not mask(u,v) & F]
                word = grow(L,F,tops)
                direct = any(not any(escapes(L,e,row) for e in tops)
                             for row in subsets(V))
                assert (word is None) == direct
                restricted = [0 if mask(i)&F else row & ~F for i,row in enumerate(M)]
                assert direct == (closure(L,restricted,F) is not None)
                checks += 1
                blocked += int(not direct)
    print("five-point link tests", checks, "blocked", blocked)
    # Constants for the contrasting family, after forbidding its B class.
    assert 33+132+2+6 == 173 < 177-3
    assert 3+144 < 177-3
    print("ordinary excess over 120W at most", 33+132+2+6,
          "required", 177-3)


if __name__ == "__main__":
    run()
