from collections import Counter
from itertools import combinations, combinations_with_replacement

HIGH_COUNT = 14
ALL = (1 << HIGH_COUNT) - 1
D_ROOT = (2, 3, 4, 5)
W_ROOT = tuple(range(6, 14))
IDS = [tuple(i for i in range(HIGH_COUNT) if (mask >> i) & 1) for mask in range(ALL + 1)]
D_PAIRS = tuple((1 << i) | (1 << j) for i, j in combinations(D_ROOT, 2))
STATS = Counter()


def edge(graph, i, j):
    graph[i] ^= 1 << j
    graph[j] ^= 1 << i


def bits(indices):
    return sum(1 << i for i in indices)


def candidates(graph, mark):
    old = graph[mark]
    free = ALL & ~(old | (1 << mark))
    for entrant in IDS[free]:
        if graph[entrant] & old:
            free ^= 1 << entrant
    return tuple(
        old | (1 << a) | (1 << b)
        for a, b in combinations(IDS[free], 2)
        if not graph[a] & (1 << b)
    )


def marked_options(graph, mark):
    """Store high supports and known unmarked high excess/shortage."""
    out = []
    for support in candidates(graph, mark):
        contacts = [(graph[u] & support).bit_count() for u in IDS[ALL & ~(support | (1 << mark))]]
        out.append((IDS[support], sum(max(0, v - 2) for v in contacts), sum(max(0, 2 - v) for v in contacts)))
    return tuple(out)


def fits(probes, bare, high_degrees):
    for selected, excess, shortage in probes:
        bare_sum = sum(bare[u] for u in selected)
        deficit_sum = sum(8 + high_degrees[u] - bare[u] for u in selected)
        if bare_sum >= 56 + excess and deficit_sum <= 10 - shortage:
            return True
    return False


def other_y_support(graph, bare, h):
    """The second Y requires four D and the first Y, with zero spare crossings."""
    ds = [u for u in range(2, HIGH_COUNT) if bare[u] == 10 and h[u] == 4]
    for four in combinations(ds, 4):
        support = bits(four) | 1
        if graph[1] & support != graph[1]:
            continue
        if any(graph[u] & support for u in (0, *four)):
            continue
        if all((graph[u] & support).bit_count() == 2 for u in IDS[ALL & ~(support | 2)]):
            return True
    return False


def inspect(graph, branch, fixed_d):
    h = tuple(row.bit_count() for row in graph)
    ceiling = tuple(9 if i < 2 else min(10, h[i] + 7, (16 + h[i]) // 2) for i in range(HIGH_COUNT))
    STATS[(branch, "graphs")] += 1
    if not other_y_support(graph, ceiling, h):
        return
    STATS[(branch, "second_y")] += 1
    if all(fits(marked_options(graph, i), ceiling, h) for i in fixed_d):
        STATS[(branch, "fixed_pass")] += 1


def complete(graph, pairs, index, branch, fixed_d):
    if index == len(pairs):
        if branch == "paired" or graph[6].bit_count() == 4:
            inspect(graph, branch, fixed_d)
        return
    i, j = pairs[index]
    complete(graph, pairs, index + 1, branch, fixed_d)
    if graph[i] & graph[j]:
        return
    if branch != "paired" and i == 6 and graph[6].bit_count() == 4:
        return
    edge(graph, i, j)
    complete(graph, pairs, index + 1, branch, fixed_d)
    edge(graph, i, j)


def cuts(paired):
    branch = "paired" if paired else "unpaired"
    first_masks = (0,) if paired else tuple(1 << i for i in D_ROOT)
    num_pairs = 8 if paired else 7
    for first in first_masks:
        for repeated in combinations_with_replacement(D_PAIRS, num_pairs):
            masks = repeated if paired else (first, *repeated)
            expected = (4, 4, 4, 4) if paired else (3, 4, 4, 4)
            if tuple(sum(bool(mask & (1 << i)) for mask in masks) for i in D_ROOT) != expected:
                continue
            STATS[(branch, "cuts")] += 1
            graph = [0] * HIGH_COUNT
            if paired:
                edge(graph, 0, 1)
                fixed_d = D_ROOT
            else:
                edge(graph, 0, 2)
                edge(graph, 1, 6)
                fixed_d = (*D_ROOT, 6)
            for vertex, mask in zip(W_ROOT, masks):
                for i in IDS[mask]:
                    edge(graph, i, vertex)
            pairs = tuple((i, j) for i, j in combinations(W_ROOT, 2) if not graph[i] & graph[j])
            complete(graph, pairs, 0, branch, fixed_d)


if __name__ == "__main__":
    cuts(True)
    cuts(False)
    for branch, expected in (
        ("paired", (15, 203712, 203712, 0)),
        ("unpaired", (36, 102912, 864, 0)),
    ):
        summary = tuple(STATS[(branch, key)] for key in ("cuts", "graphs", "second_y", "fixed_pass"))
        print(branch, summary, flush=True)
        assert summary == expected
