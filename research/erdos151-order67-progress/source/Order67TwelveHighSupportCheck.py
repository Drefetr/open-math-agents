"""Check the high-support screen at order 67, with twelve highs and c <= 6."""

from itertools import combinations, permutations


def crossing_shapes():
    """Enumerate the bare crossings to the five high anchors up to relabeling."""
    choices = tuple(mask for mask in range(32) if mask.bit_count() in (2, 3))
    for target in ((2, 3, 3, 3, 3), (3, 3, 3, 3, 3)):
        seen = set()
        symmetries = [perm for perm in permutations(range(5))
                      if all(target[i] == target[perm[i]] for i in range(5))]

        def rows(start, left, chosen):
            if len(chosen) == 7:
                if not any(left) and chosen not in seen:
                    for perm in symmetries:
                        seen.add(tuple(sorted(
                            sum(1 << perm[i] for i in range(5) if row >> i & 1)
                            for row in chosen)))
                    yield chosen
                return
            for index in range(start, len(choices)):
                row = choices[index]
                need = tuple(left[i] - (row >> i & 1) for i in range(5))
                if min(need) >= 0:
                    yield from rows(index, need, chosen + (row,))

        yield from rows(0, target, ())


def bare_graphs(rows):
    """Complete the bare graph with edges between disjoint crossing supports."""
    adj = [0] * 12
    for j, row in enumerate(rows, 5):
        adj[j] = row
        for i in range(5):
            if row >> i & 1:
                adj[i] |= 1 << j
    optional = [(i + 5, j + 5) for i, j in combinations(range(7), 2)
                if not rows[i] & rows[j]]

    def edge_sets(index):
        if index == len(optional):
            yield tuple(adj)
            return
        u, v = optional[index]
        yield from edge_sets(index + 1)
        if adj[u].bit_count() < 4 and adj[v].bit_count() < 4:
            adj[u] ^= 1 << v
            adj[v] ^= 1 << u
            yield from edge_sets(index + 1)
            adj[u] ^= 1 << v
            adj[v] ^= 1 << u

    yield from edge_sets(0)


def replacement_supports(adj, hub):
    """Yield each possible replacement support and its allowance of c=5 anchors."""
    base = adj[hub]
    # A triangle in the relaxed bare graph cannot be part of an actual host.
    if any((base >> p & 1) and adj[p] & base for p in range(12)):
        return
    available = [i for i in range(12)
                 if i != hub and not (base >> i & 1) and not adj[i] & base]
    for i, j in combinations(available, 2):
        if adj[i] >> j & 1:
            continue
        support = base | (1 << i) | (1 << j)
        capped = sum(min(2, (adj[w] & support).bit_count())
                     for w in range(12) if w != hub and not (support >> w & 1))
        if capped >= 11:
            yield support, capped - 11


def main():
    shapes = graphs = potential = markings = survivors = 0
    for rows in crossing_shapes():
        shapes += 1
        for adj in bare_graphs(rows):
            graphs += 1
            options = {p: tuple(replacement_supports(adj, p))
                       for p in range(12) if adj[p].bit_count() == 3}
            if any(p < 5 and not supports for p, supports in options.items()):
                continue
            potential += 1
            forced = sum(1 << p for p in range(5, 12) if adj[p].bit_count() == 4)
            for assignment in range(128):
                c_five = assignment << 5
                if c_five & forced != forced:
                    continue
                markings += 1
                if all((c_five >> p & 1) or
                       any((support & c_five).bit_count() <= budget
                           for support, budget in supports)
                       for p, supports in options.items()):
                    survivors += 1

    assert (shapes, graphs, potential, markings, survivors) == (12, 4419, 125, 3460, 0)
    print(f"Checked {shapes} crossing shapes, {graphs} bare graphs and {markings} markings.")
    print(f"{potential} graphs passed the unmarked support test. {survivors} markings survived.")


if __name__ == "__main__":
    main()
