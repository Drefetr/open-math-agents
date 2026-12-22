"""Check the tight (12, 26) residue by enumerating two pinned bare-edge patterns."""

from collections import Counter
from itertools import combinations, permutations
from math import comb


PAIRS = tuple(combinations(range(6), 2))
EDGE = {pair: 1 << i for i, pair in enumerate(PAIRS)}
TRIPLES = tuple(combinations(range(6), 3))
FOURS = tuple(combinations(range(6), 4))


def edge_bits(left, right):
    return EDGE[min(left, right), max(left, right)]


def pair_bits(vertices):
    return sum(EDGE[p] for p in combinations(vertices, 2))


def vertex_bits(vertices):
    return sum(1 << v for v in vertices)


FOUR_EDGE_BITS = [pair_bits(vertices) for vertices in FOURS]
TRIPLE_BITS = [(pair_bits(vertices), vertex_bits(vertices)) for vertices in TRIPLES]


def enumerate_bases(required_edges):
    required_bits = sum(EDGE[p] for p in required_edges)
    required_vertex_bits = [vertex_bits(p) for p in required_edges]
    forbidden_if_bare = [
        edge_bits(a, w) | edge_bits(b, w)
        for a, b in required_edges
        for w in range(6)
        if w not in (a, b)
    ]
    remaining = [1 << j for j in range(15) if not (required_bits >> j) & 1]
    for selector in range(1 << len(remaining)):
        edges = required_bits
        for j, bit in enumerate(remaining):
            if selector & (1 << j):
                edges |= bit
        if any(edges & mask == mask for mask in forbidden_if_bare):
            continue
        if any(edges & mask in (0, mask) for mask in FOUR_EDGE_BITS):
            continue
        independent = [vmask for emask, vmask in TRIPLE_BITS if not edges & emask]
        triangles = [vmask for emask, vmask in TRIPLE_BITS if edges & emask == emask]
        allowed = [
            mask
            for mask in range(64)
            if not any(mask & pair == pair for pair in required_vertex_bits)
            and all(mask & group for group in independent)
            and not any(mask & group == group for group in triangles)
        ]
        yield edges, allowed


def canonical_bases(required):
    original = set(required)
    automorphisms = [
        permutation
        for permutation in permutations(range(6))
        if {tuple(sorted((permutation[i], permutation[j]))) for i, j in required}
        == original
    ]
    moves = [
        [edge_bits(p[i], p[j]) for i, j in PAIRS] for p in automorphisms
    ]
    for edges, allowed in enumerate_bases(required):
        index = [k for k in range(15) if (edges >> k) & 1]
        if all(edges <= sum(move[k] for k in index) for move in moves):
            yield edges, allowed


def exterior_candidates(base, masks, stats):
    if not masks:
        return
    full = (1 << 6) - 1
    adjacent = [vertex_bits(pair) for pair in PAIRS if base & EDGE[pair]]
    nonadjacent = [vertex_bits(pair) for pair in PAIRS if not base & EDGE[pair]]
    relations = {}
    for left in masks:
        for right in masks:
            common_adjacent = left & right
            common_nonadjacent = full ^ (left | right)
            forbidden = any(common_adjacent & p == p for p in adjacent)
            forced = any(common_nonadjacent & p == p for p in nonadjacent)
            relations[left, right] = forced, forbidden

    def visit(rows, start, remaining, forced, forbidden):
        size = len(rows)
        if size == 6:
            possible = 15 - forced.bit_count() - forbidden.bit_count()
            if not forced.bit_count() <= remaining <= forced.bit_count() + possible:
                return
            stats["profiles"] += 1
            required_edges = remaining - forced.bit_count()
            stats["edge assignments"] += comb(possible, required_edges)
            free_edges = [
                bit for bit in EDGE.values() if not (forced | forbidden) & bit
            ]
            bans = []
            for i, j, k in TRIPLES:
                common_neighbors = rows[i] & rows[j] & rows[k]
                common_nonneighbors = full ^ (rows[i] | rows[j] | rows[k])
                bans.append((pair_bits((i, j, k)), common_neighbors, common_nonneighbors))
            for selection in combinations(free_edges, required_edges):
                edges = forced | sum(selection)
                if any(edges & c in (0, c) for c in FOUR_EDGE_BITS):
                    continue
                if any(
                    (positive and edges & c == c) or (negative and not edges & c)
                    for c, positive, negative in bans
                ):
                    continue
                stats["graphs"] += 1
                print("Survivor", base, rows, edges, flush=True)
            return
        for index in range(start, len(masks)):
            next_mask = masks[index]
            next_remaining = remaining - next_mask.bit_count()
            if next_remaining < 0:
                continue
            require = forced
            forbid = forbidden
            for i, old_mask in enumerate(rows):
                must, cannot = relations[old_mask, next_mask]
                bit = EDGE[i, size]
                if must:
                    require |= bit
                if cannot:
                    forbid |= bit
            if require & forbid or require.bit_count() > next_remaining:
                continue
            visit([*rows, next_mask], index, next_remaining, require, forbid)

    visit([], 0, 26 - base.bit_count(), 0, 0)


def main():
    for label, required in [
        ("matching", [(0, 1), (2, 3), (4, 5)]),
        ("paths", [(0, 1), (0, 4), (2, 3), (2, 5)]),
    ]:
        labelled_bases = sum(1 for _ in enumerate_bases(required))
        representatives = list(canonical_bases(required))
        counts = Counter({"profiles": 0, "edge assignments": 0, "graphs": 0})
        for base, masks in representatives:
            exterior_candidates(base, masks, counts)
        print(label, labelled_bases, len(representatives), dict(counts), flush=True)
        if counts["graphs"]:
            raise SystemExit(f"Found a surviving graph for {label}")


if __name__ == "__main__":
    main()
