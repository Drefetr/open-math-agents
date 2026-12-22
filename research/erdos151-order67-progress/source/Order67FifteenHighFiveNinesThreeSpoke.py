"""Replay the three-spoke grade-eight mate in the fifteen-high, five-grade-nine case."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product

S = tuple(range(4))
N = (0, 1)
A = (2, 3)
T = 4
P = 5
H = frozenset(range(15))
GRADE_NINE = frozenset(range(5))
LAMBDA = frozenset((*A, T))
PAIR_MASKS = tuple((1 << u) | (1 << v) for u, v in combinations(S, 2))


def graph(singletons, pairs):
    adjacent = [set() for _ in H]

    def link(u, v):
        adjacent[u].add(v)
        adjacent[v].add(u)

    for u in (*N, P):
        link(T, u)
    for v, u in enumerate(singletons, 6):
        link(P, v)
        link(u, v)
    for v, mask in enumerate(pairs, 10):
        for u in S:
            if mask & (1 << u):
                link(u, v)
    return adjacent


def excess(adjacent, selected, marked):
    return sum(max(0, len(adjacent[v] & selected) - 2) for v in H - selected - {marked})


def options(adjacent, marked):
    old = adjacent[marked]
    for pair in combinations(sorted(H - old - {marked}), 2):
        selected = old | set(pair)
        if any(adjacent[v] & selected for v in selected):
            continue
        # B <= 68 + number of selected grade-nine highs; E >= 6 at the mark.
        slack = len(selected & GRADE_NINE) - 1 - excess(adjacent, selected, marked)
        slack -= LAMBDA <= selected
        if slack >= 0:
            yield pair, slack


def canonical(singletons, pairs):
    shapes = []
    for flip_n in (0, 1):
        for flip_a in (0, 1):
            change = (flip_n, 1 - flip_n, 2 + flip_a, 3 - flip_a)
            shapes.append((
                tuple(sorted(change[i] for i in singletons)),
                tuple(sorted(sum(1 << change[i] for i in S if mask >> i & 1) for mask in pairs)),
            ))
    return min(shapes)


def cases():
    starting = 0
    rejects = [0 for _ in S]
    remaining = []
    for singletons in combinations_with_replacement(S, 4):
        for pairs in combinations_with_replacement(PAIR_MASKS, 5):
            adjacent = graph(singletons, pairs)
            if any(len(adjacent[u]) != 4 for u in S):
                continue
            starting += 1
            for marked in S:
                if not tuple(options(adjacent, marked)):
                    rejects[marked] += 1
                    break
            else:
                remaining.append(canonical(singletons, pairs))
    result = sorted(set(remaining))
    assert (starting, rejects, len(remaining)) == (101, [44, 27, 11, 8], 11)
    assert result == [
        ((0, 0, 2, 2), (3, 10, 10, 12, 12)),
        ((0, 1, 2, 3), (3, 3, 12, 12, 12)),
        ((0, 1, 2, 3), (3, 5, 10, 12, 12)),
        ((0, 1, 2, 3), (5, 5, 10, 10, 12)),
        ((2, 2, 3, 3), (3, 5, 5, 10, 10)),
    ]
    return result


PAIR_COLUMNS = tuple(range(10, 15))
LOW_DUMMIES = (15, 16)


def all_links():
    for size in (3, 4):
        for count_low in range(3):
            for highs in combinations(PAIR_COLUMNS, size - count_low):
                vertices = (*highs, *LOW_DUMMIES[:count_low])
                pairs = tuple(combinations(vertices, 2))
                triples = tuple(set(combinations(t, 2)) for t in combinations(vertices, 3))
                for choice in range(1 << len(pairs)):
                    edges = {p for i, p in enumerate(pairs) if choice >> i & 1}
                    if any(not (edges & t) or t <= edges for t in triples):
                        continue
                    if set().union(*(set(e) for e in edges)) != set(vertices):
                        continue
                    if count_low == 2 and LOW_DUMMIES not in edges:
                        continue
                    yield highs, vertices, edges, tuple(e for e in pairs if e not in edges)


LINKS = tuple(all_links())


def completions(base, root_options):
    allowed = []
    for u, v in combinations(range(6, 15), 2):
        if base[u] & base[v]:
            continue
        for marked, (pair, slack) in root_options:
            chosen = base[marked] | set(pair)
            if u not in chosen and v in chosen:
                inside, outside = v, u
            else:
                inside, outside = u, v
            if inside not in chosen:
                continue
            if outside in chosen or (slack == 0 and len(base[outside] & chosen) >= 2):
                break
        else:
            allowed.append((u, v))
    adjacent = [set(row) for row in base]

    def visit(i):
        if i == len(allowed):
            yield adjacent
            return
        yield from visit(i + 1)
        u, v = allowed[i]
        if not adjacent[u] & adjacent[v]:
            adjacent[u].add(v)
            adjacent[v].add(u)
            yield from visit(i + 1)
            adjacent[u].remove(v)
            adjacent[v].remove(u)

    yield from visit(0)


def test(adjacent, marked_choices, masks):
    grade_budgets = []
    for marked, (pair, _) in marked_choices:
        support = adjacent[marked] | set(pair)
        slack = len(support & GRADE_NINE) - 1 - excess(adjacent, support, marked) - (LAMBDA <= support)
        if slack < 0:
            return None
        grade_budgets.append((support - GRADE_NINE, slack))
    root_highs = adjacent[P]
    for highs, vertices, edges, nonedges in LINKS:
        if any(adjacent[u] & root_highs for u in highs):
            continue
        if any(v < 15 and masks[u - 10] & masks[v - 10] for u, v in edges):
            continue
        if any(v < 15 and v in adjacent[u] for u in highs for v in highs if u != v):
            continue
        if len(vertices) == 3 and not any(
            v >= 15 and (u >= 15 or masks[u - 10] == 12)
            for u, v in edges
        ):
            continue

        # A grade-eight high extra with at most one complementary bare W
        # neighbor has no nonbare low edge. Each link edge is nonbare.
        forced_below_eight = {u for u, v in edges if u < 15 <= v and len(adjacent[u]) <= 3}
        if any(len(chosen & forced_below_eight) > slack for chosen, slack in grade_budgets):
            continue
        for u, v in nonedges:
            support = root_highs | ({u} if v >= 15 else {u, v})
            # Two nonadjacent extra lows already fail the raw maximum-ten floor.
            if u >= 15:
                break
            slack = 3 * len(support) + 50 + 1 - 63 - 6 - excess(adjacent, support, P)
            if len(support & forced_below_eight) > slack:
                break
        else:
            yield highs, vertices, edges, forced_below_eight


def main():
    expected = [
        (128, 0, 0),
        (1, 0, 0),
        (128, 3, 4),
        (64, 3, 21),
        (65536, 16, 112),
    ]
    forcing_pairs = [None, None, (10, 11), (10, 11), (11, 12)]
    all_cases = cases()
    for number, (singletons, masks) in enumerate(all_cases):
        base = graph(singletons, masks)
        counts = Counter()
        for choices in product(*(tuple(options(base, u)) for u in S)):
            marked_choices = list(enumerate(choices))
            for adjacent in completions(base, marked_choices):
                counts["graphs"] += 1
                survivors = tuple(test(adjacent, marked_choices, masks))
                if not survivors:
                    continue
                counts["with-extra-link"] += 1
                counts["extra-links"] += len(survivors)
                pair = forcing_pairs[number]
                assert pair is not None
                for highs, vertices, edges, _ in survivors:
                    assert len(highs) == 4 and highs == vertices
                    assert set(pair) <= set(highs) and pair not in edges
                    selected = adjacent[P] | set(pair)
                    assert sum(max(0, len(adjacent[v] & selected) - 2) for v in S) >= 3
                    assert all(len(adjacent[v]) <= 3 for v in selected - GRADE_NINE)
        result = tuple(counts[key] for key in ("graphs", "with-extra-link", "extra-links"))
        assert result == expected[number], (number, result)
        print(singletons, masks, *result, flush=True)


if __name__ == "__main__":
    main()
