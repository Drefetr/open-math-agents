"""Intrinsic deletion checks for the deterministic step in IntrinsicLayers.md."""
from itertools import combinations
from cut_rewiring import conflicts, edge, powers
from shore_copies import neighbours


def check():
    labels = set(range(3))
    graph = set()
    bases = []
    for i in range(2):
        base = set()
        for u in labels:
            x, y = (i, u, 0), (i, u, 1)
            base.update((x, y))
            graph.update((edge(x, y), edge(x, u), edge(y, u)))
        bases.append(base)
    # A tip shared by several base edges in both layers.
    tip = "tip"
    for b in bases:
        for x in b:
            if x[2] == 0:
                graph.add(edge(x, tip))
        for x, y in combinations([x for x in b if x[2] == 0], 2):
            if x[1] == 0 or y[1] == 0:
                graph.add(edge(x, y))
    v = labels | set.union(*bases) | {tip}
    bad = conflicts(v, graph)
    assert all(not any(p <= b for p in bad) for b in bases)
    assert not any(all(edge(x, y) in graph for x, y in combinations(q, 2))
                   for q in combinations(v, 4))
    count = changed = 0
    for k in range(3):
        for deleted in combinations(v, k):
            z = set(deleted)
            closed = z.union(*(neighbours(graph, x) for x in z))
            rem = v-z
            actual = conflicts(rem, {e for e in graph if e <= rem})
            for b in bases:
                if z == {tip}:
                    assert any(p <= b for p in actual)
                changed += any(p <= b-z for p in actual)
                kept = b-closed
                live = {u for u in labels-z if not (neighbours(graph, u) & (b-kept))}
                for a in powers(labels):
                    selected = a & live
                    old = {x for x in kept if x[1] not in selected or x[2] == 1}
                    t = old | selected
                    assert not any(p <= t for p in actual)
                    for x in sorted(rem-t, key=str):
                        if not any(p <= t | {x} for p in actual):
                            t.add(x)
                    assert t & live == selected and t & kept == old
                    count += 1
    assert changed
    print("Intrinsic extensions:", count, "unsafe untrimmed base cases:", changed)


if __name__ == "__main__":
    check()
