"""Local three-edge identities for Wings.md, independent of graph order."""
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")

edges = frozenset(range(3))
subsets = [frozenset(i for i in edges if mask & (1 << i)) for mask in range(8)]
split = [s for s in subsets if 0 < len(s) < 3]


def arcs(first, second):
    diff = first ^ second
    if len(diff) < 2:
        return set()
    minority, = first if len(first) == 1 else edges - first
    assert minority in diff
    pairs = {(minority, i) for i in diff - {minority}}
    if len(diff) == 3:
        pairs |= {(j, i) for i, j in pairs}
    return pairs


def check():
    counts = [0] * 4
    closed = blocks = 0
    for first, second in product(split, repeat=2):
        diff = first ^ second
        graph = arcs(first, second)
        assert arcs(second, first) == {(j, i) for i, j in graph}
        counts[len(diff)] += 1
        for change in subsets:
            if not change <= diff:
                continue
            ok = all(i not in change or j in change for i, j in graph)
            valid = (first ^ change) in split
            assert not ok or valid
            if len(diff) < 3:
                assert ok == valid
            closed += ok
        for hybrid in split:
            if not first <= hybrid <= first | second or len(hybrid) != 2:
                continue
            b, = edges - hybrid
            if b in second:
                assert first - second
                for a in first - second:
                    assert (b, a) in graph
                    blocks += 1
    print("pairs by disagreement count", *counts)
    print("closed flips", closed, "blocking arcs", blocks)


if __name__ == "__main__":
    check()
