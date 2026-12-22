"""Independent labeled replay of the six-P cut exclusion at two distinct V centers."""

from collections import Counter
from itertools import combinations, product


P = frozenset(range(6))
H = frozenset(range(14))
Q = tuple(range(8, 14))
COUNTS = Counter(p_graphs=0, crossing_cuts=0, passes=0)


def check_stars(p_graph, columns):
    certain = [set() for _ in H]
    for u, neighbors in enumerate(p_graph):
        certain[u].update(neighbors)
    for center, leaf in [(0, 6), (1, 7)]:
        certain[center].add(leaf)
        certain[leaf].add(center)
    for u, mask in zip(Q, columns):
        certain[u].update(mask)
        for p in mask:
            certain[p].add(u)
    possible = [set(row) for row in certain]
    for u, v in combinations(Q, 2):
        if certain[u].isdisjoint(certain[v]):
            possible[u].add(v)
            possible[v].add(u)
    max_b = [10] * 6 + [8, 8] + [min(9, 6 + len(possible[u])) for u in Q]
    max_c = [5] * 6 + [7, 7] + [min(6, 9 - len(certain[u])) for u in Q]
    for p in P:
        support = certain[p]
        outsiders = H - support - {p}
        potential_high_sum = sum(max_b[u] for u in support)
        forced_excess = sum(max(0, len(certain[u] & support) - 2) for u in outsiders)
        forced_missing = sum(max(0, 2 - len(possible[u] & support)) for u in outsiders)
        if potential_high_sum - forced_excess < 46:
            return False
        if sum(7 - max_c[u] for u in support) + forced_missing > 10:
            return False
    return True


def scan_columns(p_graph):
    degrees = list(map(len, p_graph))
    joined_centers = int(1 in p_graph[0])
    remaining = [5 - d - int(p < 2) for p, d in enumerate(degrees)]
    allowances = [4 + joined_centers - degrees[p] if p < 2 else 1 + len(p_graph[p] & {0, 1}) - degrees[p]
                  for p in P]
    if min(remaining + allowances) < 0:
        return
    COUNTS['p_graphs'] += 1
    supports = [frozenset(group) for amount in range(6) for group in combinations(sorted(P), amount)
                if all(v not in p_graph[u] for u, v in combinations(group, 2))]
    required_bonus = 16 - degrees[0] - degrees[1]

    def complete(index, columns, rows, room, bonus):
        left = 6 - len(columns)
        if max(rows) > left or bonus + 3 * left < required_bonus:
            return
        if not left:
            COUNTS['crossing_cuts'] += 1
            if check_stars(p_graph, columns):
                COUNTS['passes'] += 1
            return
        forced = {u for u in P if rows[u] == left}
        nonempty = {u for u in P if rows[u] > 0}
        for i in range(index, len(supports)):
            chosen = supports[i]
            charge = max(0, len(chosen) - 3)
            if forced <= chosen <= nonempty and all(room[u] >= charge for u in chosen):
                complete(i, columns + [chosen], [n - int(u in chosen) for u, n in enumerate(rows)],
                         [n - charge * int(u in chosen) for u, n in enumerate(room)],
                         bonus + (1 - charge) * len(chosen))

    complete(0, [], remaining, allowances, 0)


def main():
    edges = list(combinations(range(6), 2))
    for edge_states in product((False, True), repeat=len(edges)):
        graph = [set() for _ in P]
        for (u, v), edge in zip(edges, edge_states):
            if edge:
                graph[u].add(v)
                graph[v].add(u)
        degrees = list(map(len, graph))
        if not all(2 <= degrees[u] <= 4 for u in (0, 1)) or min(degrees[2:]) < 1:
            continue
        if any(graph[u] & graph[v] for u in P for v in graph[u]):
            continue
        scan_columns(graph)
    print(dict(COUNTS))
    assert COUNTS == {"p_graphs": 599, "crossing_cuts": 4963, "passes": 0}


if __name__ == '__main__':
    main()
