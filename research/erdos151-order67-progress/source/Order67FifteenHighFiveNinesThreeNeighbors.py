"""Necessary high-cut census of the last three-old case, with all lower grades optimistic."""
from collections import Counter
from itertools import combinations, combinations_with_replacement

E, R1, R2, S0, T, P, X, Y = range(8)
S = (E, R1, R2, S0)
R = (R1, R2, S0)
H = frozenset(range(15))
GRADE_NINE = frozenset(range(5))
LAMBDA = {T, S0, P}
T_GOOD_ANCHORS = {R1, R2, S0, P}
PAIR = tuple(combinations(S, 2))


def bare_high_graph(singletons, pairs, old_at_mate):
    h = [set() for _ in H]

    def link(u, v):
        h[u].add(v)
        h[v].add(u)

    for s in (E, R1, R2):
        link(T, s)
    for s in old_at_mate:
        link(P, s)
    for x, label in zip((X, Y), singletons, strict=True):
        link(x, label)
    for x, labels in enumerate(pairs, 8):
        for label in labels:
            link(x, label)
    return h


def excess(adj, support, u):
    return sum(max(0, len(adj[v] & support) - 2) for v in H - support - {u})


def possible(adj, support):
    return not any(adj[v] & support for v in support)


def pure_r_choices(adj, r):
    for ps in combinations(sorted(H - adj[r] - {r}), 2):
        support = adj[r] | set(ps)
        if set(ps) <= T_GOOD_ANCHORS or not possible(adj, support):
            continue
        slack = len(support & GRADE_NINE) - 1 - excess(adj, support, r) - (LAMBDA <= support)
        if slack >= 0:
            yield ps, slack


def main():
    totals = Counter()
    for singletons in combinations_with_replacement(S, 2):
        for pairs in combinations_with_replacement(PAIR, 7):
            for p_old in ((X,), (Y,), (X, Y)):
                adj = bare_high_graph(singletons, pairs, p_old)
                if tuple(len(adj[s]) for s in S) != (7, 4, 4, 4):
                    continue
                totals["cuts"] += 1
                if excess(adj, adj[E], E) > 2:
                    totals["E"] += 1
                    continue
                for r in R:
                    if not tuple(pure_r_choices(adj, r)):
                        totals[r] += 1
                        break
                else:
                    totals["survivors"] += 1
    result = tuple(totals[key] for key in ("cuts", "E", *R, "survivors"))
    if result != (138, 18, 98, 19, 3, 0):
        raise ValueError(f"Unexpected three-neighbor census: {result}")
    print(*result)
    return result


if __name__ == "__main__":
    main()
