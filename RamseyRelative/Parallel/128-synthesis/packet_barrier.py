"""PacketBarrier finite checks. No Ramsey tables or large graph search."""
from random import Random
from itertools import combinations
from record_splits import subsets, rank, e

rng = Random(151)
path = {e(j, j+1) for j in range(3)}
pentagon = path | {e(3, 4), e(4, 0)}


def H(a, q):
    return a if a < 2 else (q+1)*a+1


def module(m, q):
    labels = set(range(m))
    groups = [frozenset([i, i+1]) for i in range(0, m, 2)]
    assert rank({2, 4}, pentagon) == 2
    assert all(rank(set(range(5))-b, pentagon) == 2 for b in subsets({0, 1}))
    assert e(0, 3) not in path
    # Contributions outside the code pentagons and the Ramsey summand.
    base = 2*m*(2*q+1)+1

    def optimum(b, arrived):
        assert len(arrived) % 2 == 0
        a = b | arrived
        total = len(b)+int(not a)+q*len(arrived)
        for i in labels:
            blocked = ({0} if i in a else set()) | ({3} if a-{i} else set())
            total += (q+1)*rank(set(range(4))-blocked, path)
            total += q*rank(set(range(5))-(blocked & {0}), pentagon)
        return total

    original = {b: optimum(b, set()) for b in subsets(labels)}
    for a in original:
        assert base-max(n for b, n in original.items() if a <= b)+len(a) == H(len(a), q)
        for active in subsets(groups):
            arrived = frozenset().union(*active)
            assert optimum(a, arrived) <= base-int(bool(active))
    print("original and joint installation", m, q, len(original)*2**len(groups))


def code_test(m, q):
    s = m*q
    h = H(m, q)
    words = [[(i & j).bit_count() % 2 for j in range(m)]*(32*q)
             for i in range(m)]
    n = len(words[0])
    assert all(sum(x != y for x, y in zip(a, b)) == 16*s
               for a, b in combinations(words, 2))
    assert 16*s-s-1 > 8*h
    for case in range(12):
        # An available set is indexed by coordinate, then bit.
        available = [{0, 1} for _ in range(n)]
        deleted = set(rng.sample(range(2*n), s+1))
        for x in deleted:
            available[x//2].remove(x % 2)
        for j in range(n):
            if case % 3 == 0:
                available[j].discard(words[0][j])
            elif case % 3 == 1:
                available[j].discard(rng.randrange(2))
        small = [i for i, w in enumerate(words)
                 if sum(x in a for x, a in zip(w, available)) <= 4*h]
        assert len(small) <= 1
        if small:
            # Covering a label leaves its opposite bits for a repeated pair.
            assert small == [0]
            assert all(sum(x != y and 2*j+x not in deleted and 2*j+y not in deleted
                           for j, (x, y) in enumerate(zip(words[0], w))) > h
                       for w in words[1:])
        # Reserve a coordinate for a possible prescribed contact.
        # Derandomize with E[2^(h-hits)]; multiply by 4^n for integrality.
        columns = available[1:]
        remaining = [i for i in range(m) if i not in small]
        weights = {}
        for i in remaining:
            counts = [len(a) for j, a in enumerate(columns, 1) if words[i][j] in a]
            assert len(counts) >= 4*h
            weights[i] = (1 << h)*2**counts.count(1)*3**counts.count(2)*4**(n-len(counts))
        limit = 4**n
        assert sum(weights.values()) < limit
        hits = dict.fromkeys(remaining, 0)
        for j, a in enumerate(columns, 1):
            if not a:
                continue

            def score(x, i):
                hit = words[i][j] == x
                if len(a) == 1:
                    return weights[i]
                return weights[i]//3*(2 if hit else 4)

            x = min(a, key=lambda bit: sum(score(bit, i) for i in remaining))
            weights = {i: score(x, i) for i in remaining}
            for i in remaining:
                hits[i] += words[i][j] == x
        assert sum(weights.values()) < limit
        assert all(t > h for t in hits.values())
    print("row obstructions", m, q)


def prices():
    # Synthetic superadditive staircases, including decreasing jumps.
    for m, q in ((4, 1), (8, 3), (16, 4)):
        n = 100*m*q
        M = [i*i//100+2*i+30*(i//13)**2 for i in range(2*n+1)]
        slope = M[-1]//n+1
        c = 2*n
        while True:
            step = next((j for j in range(1, c+1) if M[c]-M[c-j] > slope*j), 0)
            if not step:
                break
            c -= step
        assert c >= n
        L = (q+2)*slope
        for a in range(1, m+1):
            h = H(a, q)
            for d in range(1, h+1):
                D = m*(q+1)+L*a-M[h-d]
                assert D+m-(H(m, q)-d) > M[c]-M[c-d]
    print("regular endpoint and total budgets ok")


if __name__ == "__main__":
    for args in ((4, 2), (8, 3)):
        module(*args)
        code_test(*args)
    prices()
