"""Independent set-based replay of the nine- and eight-P high-star screens."""

from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, permutations, product
import sys


M = 8 if '--m8' in sys.argv else 9
P = tuple(range(M))
U = tuple(range(M, 14))
H = frozenset(P + U)
PAIRS = tuple(combinations(U, 2))


def u_graphs():
    seen = set()
    for mask in range(1 << len(PAIRS)):
        edges = frozenset(e for i, e in enumerate(PAIRS) if mask & (1 << i))
        if edges in seen:
            continue
        if any({(a, b), (a, c), (b, c)} <= edges for a, b, c in combinations(U, 3)):
            continue
        group = []
        for order in permutations(U):
            renamed = dict(zip(U, order))
            image = frozenset(tuple(sorted((renamed[a], renamed[b]))) for a, b in edges)
            seen.add(image)
            if image == edges:
                group.append(tuple(renamed[u] - U[0] for u in U))
        yield tuple(frozenset(v for v in U if tuple(sorted((u, v))) in edges) for u in U), group


def profiles(stats):
    possible = defaultdict(list)
    sequences = defaultdict(list)
    for e in combinations_with_replacement(range(5), M):
        sequences[sum(e)].append((e, sum(i*i for i in e)))
    for inner, autos in u_graphs():
        stats['uGraphs'] += 1
        degree = tuple(map(len, inner))
        for k in product(*(range(10 - d) for d in degree)):
            incident = sum(k)
            if incident % 2 != M % 2 or incident > 4*M:
                continue
            c = tuple(min(6, 9 - x - d) for x, d in zip(k, degree))
            deficit = sum(x * (y - 5) for x, y in zip(k, c))
            if deficit < 0:
                continue
            cap = sum(x * (y + d + 2) for x, y, d in zip(k, c, degree)) - 2*M*len(U)
            choices = [(e, cap - squares) for e, squares in sequences[incident] if squares <= cap]
            if not choices or any(tuple(k[i] for i in a) < k for a in autos):
                continue
            stats['profiles'] += 1
            for e, margin in choices:
                possible[e].append((inner, k, c, margin))
    return possible


def p_graphs(required):
    graph = [set() for _ in P]
    need = list(required)

    def assign(i):
        if i == len(P):
            yield tuple(map(frozenset, graph))
            return
        available = tuple(j for j in P[i+1:] if need[j] and not graph[i] & graph[j])
        for neighbors in combinations(available, need[i]):
            capped = set(neighbors)
            if any(need[j] - (j in capped) > sum(
                l != j and need[l] - (l in capped) > 0 and not graph[j] & graph[l]
                for l in P[i+1:]
            ) for j in P[i+1:]):
                continue
            for j in neighbors:
                graph[i].add(j)
                graph[j].add(i)
                need[j] -= 1
            yield from assign(i + 1)
            for j in neighbors:
                graph[i].remove(j)
                graph[j].remove(i)
                need[j] += 1

    yield from assign(0)


def p_orbits(e, stats):
    parts = tuple(tuple(p for p in P if e[p] == grade) for grade in sorted(set(e)))
    seen = set()
    for graph in p_graphs(tuple(5 - i for i in e)):
        stats['pGraphs'] += 1
        code = tuple(tuple(sorted(row)) for row in graph)
        if code in seen:
            continue
        stats['pOrbits'] += 1
        for parts_image in product(*(permutations(part) for part in parts)):
            renamed = [p for part in parts_image for p in part]
            image = [() for _ in P]
            for p in P:
                image[renamed[p]] = tuple(sorted(renamed[i] for i in graph[p]))
            seen.add(tuple(image))
        yield graph


def screen(e, data, graph, stats):
    if any(sum(max(0, len(graph[p] & graph[v]) - 2) for v in P if v != p and v not in graph[p])
           > 4 - e[p] for p in P):
        return
    masks = defaultdict(list)
    eligible = tuple(i for i in P if e[i])
    for n in range(len(eligible) + 1):
        for group in combinations(eligible, n):
            support = frozenset(group)
            if all(not graph[p] & support for p in support):
                masks[n].append((support, sum(max(0, len(graph[p] & support) - 2)
                                              for p in P if p not in support)))

    for inner, k, c, margin in data:
        degrees = list(e)
        cut = {}
        order = tuple(sorted(U, key=lambda u: len(masks[k[u-M]])))

        def examine():
            stats['fullCuts'] += 1
            complete = tuple(graph[p] | {u for u in U if p in cut[u]} for p in P) + tuple(
                inner[u-M] | cut[u] for u in U
            )
            grade = (10,) * M + tuple(a + b + len(row) for a, b, row in zip(c, k, inner))
            for p in P:
                star = complete[p]
                needs = [len(star & complete[u]) for u in H - star - {p}]
                if sum(max(0, 2 - i) for i in needs) > sum(c[u-M] - 5 for u in star if u in U):
                    return
                if sum(max(0, i - 2) for i in needs) > sum(grade[u] for u in star) - 46:
                    return
            stats['stars'] += 1

        def assign(i, slack):
            if i == len(U):
                examine()
                return
            now = order[i]
            left = len(U) - i - 1
            mandatory = {p for p in P if degrees[p] > left}
            for support, excess in masks[k[now-M]]:
                if excess > slack or not mandatory <= support or any(not degrees[p] for p in support):
                    continue
                if any(support & cut[v] for v in inner[now-M] if v in cut):
                    continue
                cut[now] = support
                for p in support:
                    degrees[p] -= 1
                assign(i+1, slack-excess)
                for p in support:
                    degrees[p] += 1
                cut.pop(now)

        assign(0, margin)


if __name__ == '__main__':
    stats = Counter()
    candidates = profiles(stats)
    stats['degreeSequences'] = len(candidates)
    for e, data in candidates.items():
        for graph in p_orbits(e, stats):
            screen(e, data, graph, stats)
    print(dict(stats) | {'stars': stats['stars']})
    assert stats['stars'] == 0
