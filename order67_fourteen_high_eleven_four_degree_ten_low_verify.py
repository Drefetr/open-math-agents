"""Check exclusive low demands in the four-degree-ten residual projections."""

from collections import Counter
import json
import sys


HIGH = frozenset(range(14))
FLOOR = {9: 52, 10: 63, 11: 74}


def exclusive_demand(row):
    bare = row["grade"]
    graph = [frozenset(i for i in HIGH if mask >> i & 1) for mask in row["graph"]]
    low = [bare[i] - len(graph[i]) for i in range(14)]
    assert Counter(zip(bare, low)) == {(10, 6): 2, (10, 5): 2, (9, 7): 6, (9, 6): 4}
    core = frozenset(i for i in HIGH if (bare[i], low[i]) in {(10, 5), (9, 6)})
    right = graph[min(core)] & core
    left = core - right
    assert len(left) == len(right) == 3
    assert all(graph[i] & core == right for i in left)
    assert all(graph[i] & core == left for i in right)

    def independent_sets(selected, available):
        if not available:
            yield selected
            return
        v = min(available)
        rest = available - {v}
        yield from independent_sets(selected, rest)
        yield from independent_sets(selected | {v}, rest - graph[v])

    supports = tuple(independent_sets(frozenset(), HIGH))
    total = 0
    for mark in range(14):
        possible = []
        for chosen in supports:
            if mark in chosen:
                continue
            t = len(chosen)
            retained = len(chosen & graph[mark])
            lost = len(graph[mark]) - retained
            for n in range(max(bare[mark] + lost, t, 9), 12):
                moves = n - bare[mark]
                if t > len(graph[mark]) + 2 * moves - lost:
                    continue
                if moves == lost == 1:
                    (discarded,) = graph[mark] - chosen
                    if any(discarded not in graph[v] for v in chosen - graph[mark]):
                        continue
                r = max(0, low[mark] - moves + lost)
                if t + r > n:
                    continue
                crossings = [len(graph[v] & chosen) for v in HIGH - chosen - {mark}]
                shortage = sum(max(0, 2 - k) for k in crossings)
                excess = max(0, retained + r - 2) + sum(max(0, k - 2) for k in crossings)
                ordinary = 17 * n - 134 - excess - sum(14 - bare[v] for v in chosen)
                raw = 5 * (n - t) + sum(bare[v] for v in chosen) - FLOOR[n] - excess
                marked = 5 * n + 28 + t - r - FLOOR[n] - shortage
                marked -= sum(8 - low[v] for v in chosen)
                spare = min(ordinary, raw, marked)
                if spare >= 0:
                    possible.append(max(0, r - shortage - spare))
        assert possible, f"Mark {mark} has no terminal option"
        total += min(possible)
    assert sum(low) + 4 * total > 5 * 53
    return total


if __name__ == "__main__":
    rows = [json.loads(line) for line in sys.stdin if line.strip()]
    bounds = [exclusive_demand(row) for row in rows if "graph" in row]
    census = Counter(bounds)
    assert census == {46: 4, 48: 9, 49: 5}
    print("Verified exclusive low demands:", dict(sorted(census.items())))
