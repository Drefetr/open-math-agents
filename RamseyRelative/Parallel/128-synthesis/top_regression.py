"""Eight-vertex top-selection regression. Run with assertions enabled."""
from itertools import combinations

V = frozenset(range(8))
E = {frozenset(map(int, e)) for e in "01 05 06 13 16 17 24 34 35 56 67".split()}


def choose(s, k):
    return map(frozenset, combinations(sorted(s), k))


def subsets(s):
    for k in range(len(s)+1):
        yield from choose(s, k)


def clique(s):
    return all(e in E for e in choose(s, 2))


triangles = {t for t in choose(V, 3) if clique(t)}
bare = {e for e in E if not any(e <= t for t in triangles)}
conflicts = triangles | bare


def survivors(top, kept):
    outside = V - top
    removed = top - kept
    # Directly test all original conflicts meeting a returned pivot.
    direct = {x for x in subsets(outside)
              if not any(f & removed and f <= top | x for f in conflicts)}
    # Independently construct the eligible vertices and edges of J_B.
    available = set()
    for w in outside:
        forced = {i for i in top if {i, w} in bare}
        for e in choose(top, 2):
            if e | {w} in triangles:
                forced.update(e)
        if forced <= kept:
            available.add(w)
    edges = {e for e in choose(available, 2)
             if any(e | {i} in triangles for i in removed)}
    independent = {x for x in subsets(available) if not any(e <= x for e in edges)}
    assert direct == independent
    return max(map(len, independent))


def check_copies(profile, sparse):
    # Optimize over all allocations independently of the closed form.
    best = [0]
    for h in range(1, 101):
        nxt = [-1]*(5*h+1)
        for b, score in enumerate(best):
            for k, value in enumerate(profile):
                nxt[b+k] = max(nxt[b+k], score+value)
        best = nxt
        for b, score in enumerate(best):
            expected = 3*b//5 if sparse else min(b, (b+h)//2)
            assert score == expected
        assert 2*h-(9*h//5) == (h+4)//5


if __name__ == "__main__":
    assert not any(clique(s) for s in choose(V, 4))
    safe = [s for s in subsets(V) if not any(f <= s for f in conflicts)]
    cap = max(map(len, safe))
    tops = [s for s in safe if len(s) == cap]
    assert cap == 5 and len(tops) == 3
    expected = {"02367": 2, "01457": 3, "01257": 3}
    for t in tops:
        name = "".join(map(str, sorted(t)))
        count = sum(e <= t for e in E)
        assert count == expected[name]
        profile = [max(survivors(t, b) for b in choose(t, k)) for k in range(6)]
        assert profile == ([0, 0, 1, 1, 2, 3] if count == 2 else [0, 1, 1, 2, 2, 3])
        check_copies(profile, count == 2)
        print(name, count, profile)
    print("All 96 retained subsets and all budgets through 100 copies passed.")
