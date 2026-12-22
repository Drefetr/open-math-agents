"""Set-based replay of the three-degree-ten screen at ordinary independence eleven."""

from itertools import combinations, combinations_with_replacement

D = 0
P = (1, 2)
A = (3, 4, 5, 6)
W = (7, 8, 9, 10, 11, 12, 13)
CHOSEN = P + A
ALL = set(range(14))
TEN = {D, *P}
COLUMNS = tuple(combinations(CHOSEN, 2))
BARE = (10, 10, 10) + (9,) * 11


def bounds(graph, mark, chosen, order, lows, deficits):
    floor = 63 if order == 10 else 74
    raw = sum(BARE[i] for i in chosen) + 5 * (order - len(chosen))
    raw -= lows + len(chosen & graph[mark]) - 2
    slack = 5 * order + 28 + len(chosen) - lows - floor
    slack -= sum(deficits[i] for i in chosen)
    if raw < floor or slack < 0:
        return False
    for outside in ALL - chosen - {mark}:
        contacts = len(graph[outside] & chosen)
        raw -= max(0, contacts - 2)
        slack -= max(0, 2 - contacts)
    return raw >= floor and slack >= 0


def supports(graph, mark, retained, number):
    pool = ALL - graph[mark] - {mark}
    pool = tuple(i for i in pool if not graph[i] & retained)
    for new in combinations(pool, number):
        if all(j not in graph[i] for i, j in combinations(new, 2)):
            yield retained | set(new)


def five_spoke(graph, mark, deficits):
    old = graph[mark]
    if bounds(graph, mark, old, 10, 5, deficits):
        return True
    want = TEN - {mark}
    for number in (1, 2):
        for chosen in supports(graph, mark, old, number):
            if number == 1 and not want <= chosen:
                continue
            if bounds(graph, mark, chosen, 11, 4, deficits):
                return True
    for discarded in old:
        keep = old - {discarded}
        for chosen in supports(graph, mark, keep, 2):
            if not want <= chosen or (D not in keep and discarded not in graph[D]):
                continue
            if bounds(graph, mark, chosen, 11, 5, deficits):
                return True
    return False


def seven_spoke(graph, mark, deficits):
    return any(
        bounds(graph, mark, chosen, order, lows, deficits)
        for order, count, lows in ((10, 2, 6), (11, 4, 5))
        for chosen in supports(graph, mark, graph[mark], count)
    )


def completions(graph, eligible, position=0):
    if position == len(eligible):
        yield graph
        return
    yield from completions(graph, eligible, position + 1)
    i, j = eligible[position]
    if not graph[i] & graph[j]:
        graph[i].add(j)
        graph[j].add(i)
        yield from completions(graph, eligible, position + 1)
        graph[i].remove(j)
        graph[j].remove(i)


def census(old_p):
    old_d = set(P[:old_p] + A[:4 - old_p])
    target = tuple((5 if i in P else 2) - (i in old_d) for i in CHOSEN)
    cuts = completed = p_pass = a_pass = 0
    for columns in combinations_with_replacement(COLUMNS, 7):
        if tuple(sum(i in pair for pair in columns) for i in CHOSEN) != target:
            continue
        cuts += 1
        graph = [set() for _ in ALL]
        graph[D] = old_d.copy()
        for i in old_d:
            graph[i].add(D)
        for w, pair in zip(W, columns):
            graph[w].update(pair)
            for i in pair:
                graph[i].add(w)
        eligible = tuple((i, j) for i, j in combinations(W, 2) if not graph[i] & graph[j])
        for y in completions(graph, eligible):
            completed += 1
            deficits = tuple(8 - BARE[i] + len(y[i]) for i in range(14))
            if not all(five_spoke(y, p, deficits) for p in P):
                continue
            p_pass += 1
            if not all(seven_spoke(y, a, deficits) for a in A):
                continue
            a_pass += 1
            assert y[D] == set(A)
            assert y[P[0]] == y[P[1]] == set(W[:5])
            assert (y[W[5]] & set(A)) | (y[W[6]] & set(A)) == set(A)
            assert len(y[W[5]] & set(A)) == len(y[W[6]] & set(A)) == 2
            for i in W[:5]:
                assert y[i] == set(P)
    return cuts, completed, p_pass, a_pass


if __name__ == "__main__":
    expected = ((21, 5241, 564, 6), (28, 7438, 996, 0), (56, 45911, 3874, 0))
    for old_p, target_counts in enumerate(expected):
        counts = census(old_p)
        print(old_p, counts, flush=True)
        assert counts == target_counts
