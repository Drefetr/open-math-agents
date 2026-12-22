"""Check eleven-anchor effective budgets through 73 by local adjacency."""

from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations

from Order67FiveHighCheck import eleven_private_group_cost, eleven_residual_edge_floor
from Order67SevenHighCheck import rows


LINK_CAP = (8, 5, 2, 0)
UNIQUE_CAP = (2, 2, 1, 0)


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def edgemask(edges, pairs):
    return sum(1 << pairs[frozenset(edge)] for edge in edges)


@cache
def residuals(z, e):
    """Return one labeled representative per residual isomorphism class."""
    return tuple(generate_residuals(z, e))


def generate_residuals(z, e):
    pairs = list(combinations(range(z), 2))
    index = {frozenset(pair): i for i, pair in enumerate(pairs)}
    triples = [edgemask(combinations(t, 2), index) for t in combinations(range(z), 3)]
    cliques = [edgemask(combinations(t, 2), index) for t in combinations(range(z), 4)]
    covered = set()
    for edges in combinations(pairs, e):
        mask = edgemask(edges, index)
        if mask in covered or any(mask & t == 0 for t in triples):
            continue
        if any(mask & c == c for c in cliques):
            continue
        for perm in permutations(range(z)):
            covered.add(edgemask(((perm[u], perm[v]) for u, v in edges), index))
        adj = [0] * z
        for u, v in edges:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
        yield tuple(adj), edges


def clique(adj, vs):
    return all(adj[u] & (1 << v) for u, v in combinations(vs, 2))


def anchor_choices(adj, size):
    for mask in range(1 << len(adj)):
        if mask.bit_count() > LINK_CAP[size]:
            continue
        vs = tuple(vertices(mask))
        if size == 2 and not clique(adj, vs):
            continue
        if any(clique(adj, tri) for tri in combinations(vs, 3)):
            continue
        yield mask


def residual_subset_possible(mask, adj, blocked, known):
    vs = tuple(vertices(mask))
    if any(clique(adj, tri) for tri in combinations(vs, 3)):
        return None
    unknown = []
    for u, v in combinations(vs, 2):
        if not (adj[u] >> v) & 1:
            continue
        pair = (1 << u) | (1 << v)
        if pair in blocked:
            return None
        if pair not in known:
            unknown.append(pair)
    return tuple(unknown)


@cache
def group_min_cost(adj, size, anchor_mask, blocked, known, limit):
    z = len(adj)
    options = []
    for m in range(1 << z):
        if m & anchor_mask or m.bit_count() > limit:
            continue
        if not any(clique(adj, t) for t in combinations(vertices(m), 3)):
            options.append(m)
    tests = []
    for pick in range(1, 1 << z):
        needed = 4 - pick.bit_count()
        if not 0 <= needed <= size:
            continue
        unknown = residual_subset_possible(pick, adj, blocked, known)
        if unknown is not None:
            tests.append((pick, needed, unknown))
    best = limit + 1
    for masks in combinations_with_replacement(options, size):
        cost = sum(m.bit_count() for m in masks)
        if cost >= best:
            continue
        for pick, needed, unknown in tests:
            if sum(not (m & pick) for m in masks) < needed:
                continue
            if all(any(m & pair == pair for m in masks) for pair in unknown):
                break
        else:
            best = cost
    return best


def scan(z, e, groups, adj, edges):
    sat = groups.count(3)
    small = tuple(size for size in groups if size < 3)
    minimum_cross = sum(eleven_private_group_cost(z, size) for size in groups)
    ordinary_budget = 13 * z - 2 * e - minimum_cross
    options = {size: tuple(anchor_choices(adj, size)) for size in set(small)}
    capacity = tuple(13 - neighbors.bit_count() - sat for neighbors in adj)
    contacts = [0] * z
    selected = []

    def search(i, used_contacts):
        filled = sum(bool(mask) for mask in contacts)
        if used_contacts + z - filled > ordinary_budget:
            return
        if i < len(small):
            size = small[i]
            start = selected[-1] if i and size == small[i - 1] else 0
            for mask in options[size]:
                if mask < start:
                    continue
                vs = tuple(vertices(mask))
                if any(contacts[v].bit_count() >= capacity[v] for v in vs):
                    continue
                for v in vs:
                    contacts[v] |= 1 << i
                selected.append(mask)
                yield from search(i + 1, used_contacts + len(vs))
                selected.pop()
                for v in vs:
                    contacts[v] ^= 1 << i
            return
        if filled != z:
            return
        unique = [tuple(v for v, mask in enumerate(contacts) if mask == 1 << j)
                  for j in range(len(small))]
        if any(len(vs) > UNIQUE_CAP[size] or not clique(adj, vs)
               for size, vs in zip(small, unique)):
            return
        shared = {((1 << u) | (1 << v)): contacts[u] & contacts[v]
                  for u, v in edges}
        known = frozenset((1 << u) | (1 << v) for u, v in edges
                          if adj[u] & adj[v] or contacts[u] & contacts[v])
        blocked = frozenset(pair for pair, flags in shared.items() if flags)
        if any(residual_subset_possible(sum(1 << v for v in t), adj, blocked, known) == ()
               for t in combinations(range(z), 3)):
            return
        # A local independent-parts construction avoids every edge between the retained
        # private vertices and the selected residual set, so unknown anchor/private
        # contacts can never create a triangle in this construction.
        cross_limit = 13 * z - 2 * e - sum(m.bit_count() for m in selected)
        extra_max = cross_limit - minimum_cross
        sat_cost = group_min_cost(adj, 3, 0, blocked, known,
                                  eleven_private_group_cost(z, 3) + extra_max)
        cost = sat * sat_cost
        for j, (p, m) in enumerate(zip(small, selected)):
            blocked_j = frozenset(pair for pair, flags in shared.items() if flags & ~(1 << j))
            cost += group_min_cost(adj, p, m, blocked_j, known,
                                   eleven_private_group_cost(z, p) + extra_max)
            if cost > cross_limit:
                return
        if cost <= cross_limit:
            yield tuple(selected), cost, cross_limit

    yield from search(0, 0)


def main():
    profiles = rows(11, 73, eleven_residual_edge_floor, eleven_private_group_cost)
    assert Counter(row[0] for row in profiles) == {71: 1, 72: 10, 73: 41}
    survivors = set()
    for effective, z, e, groups, _, _ in sorted(profiles):
        counts = Counter(groups)
        profile = tuple(counts[p] for p in range(4))
        for adj, edges in residuals(z, e):
            for links, cost, budget in scan(z, e, groups, adj, edges):
                survivors.add((effective, z, e, profile, links, cost, budget))
                # The residual has no triangle and sees only these two anchors.
                # Dropping them and adjoining the five residual vertices is safe.
                assert z == 5 and links == (31, 31), (effective, profile, edges, links)
                assert not any(clique(adj, triple) for triple in combinations(range(z), 3))
    assert survivors == {(73, 5, 5, (0, 2, 0, 9), (31, 31), 45, 45)}, survivors
    print("Eleven-anchor profiles checked:", len(profiles))
    print("Only local survivor:", next(iter(survivors)))
    print("The written argument excludes this row by replacing both unsaturated anchors.")


if __name__ == "__main__":
    main()
