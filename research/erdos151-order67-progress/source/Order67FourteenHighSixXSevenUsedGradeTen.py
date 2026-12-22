"""One-passive m0 high projections, with no width-five terminal."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
import argparse
import json

from Order67TerminalScreen import ALL, vertices


X = tuple(range(6))
XM = 63
G = tuple(range(6, 13))
Q = 13
TYPES = (3, 4, 5)  # The high degrees of A, D and T, all bare grade ten.


def mask(items):
    return sum(1 << v for v in items)


def independent(adj, support):
    return all(not (adj[v] & support) for v in vertices(support))


def link(adj, v, w):
    adj[v] |= 1 << w
    adj[w] |= 1 << v


def canonical(adj, distinguish=None, labels=None):
    """An isomorphism key under permutations preserving fixed vertex labels."""
    labels = labels if labels is not None else (0,) * len(adj)
    initial = [(v == distinguish, labels[v], row.bit_count()) for v, row in enumerate(adj)]

    def encode(names):
        names_to_colors = {name: i for i, name in enumerate(sorted(set(names)))}
        return tuple(names_to_colors[name] for name in names)

    colors = encode(initial)
    while True:
        names = [(colors[v], tuple(sorted(colors[w] for w in vertices(row))))
                 for v, row in enumerate(adj)]
        refined = encode(names)
        if refined == colors:
            break
        colors = refined
    blocks = defaultdict(list)
    for v, color in enumerate(colors):
        blocks[color].append(v)
    perms = []
    for color in sorted(blocks):
        group = tuple(blocks[color])
        twins = all((adj[a] ^ adj[b]) & ~((1 << a) | (1 << b)) == 0
                    for a, b in combinations(group, 2))
        perms.append((group,) if twins else tuple(permutations(group)))
    out = None
    for order in product(*perms):
        seq = tuple(v for block in order for v in block)
        mapped = [0] * len(adj)
        for i, v in enumerate(seq):
            mapped[v] = 1 << i
        key = tuple(sum(mapped[w] for w in vertices(adj[v])) for v in seq)
        if out is None or key < out[0]:
            out = key, tuple(labels[v] for v in seq)
    return out


@cache
def triangle_free_atlas(n):
    if n == 0:
        return ((),)
    seen = set()
    for graph in triangle_free_atlas(n - 1):
        for neighbors in range(1 << (n - 1)):
            if not independent(graph, neighbors):
                continue
            bits = tuple(row | ((1 << (n - 1)) if neighbors & (1 << v) else 0)
                         for v, row in enumerate(graph)) + (neighbors,)
            seen.add(canonical(bits)[0])
    return tuple(sorted(seen))


def generic_skeletons(h):
    seen = set()
    for base in triangle_free_atlas(7):
        for hood in combinations(range(7), h):
            q_mask = mask(hood)
            if not independent(base, q_mask):
                continue
            expanded = tuple(row | ((1 << 7) if q_mask & (1 << i) else 0)
                             for i, row in enumerate(base)) + (q_mask,)
            canon, _ = canonical(expanded, distinguish=7)
            assert canon[-1].bit_count() == h
            seen.add(canon)
    yield from sorted(seen)


def typed_skeletons(skeleton, h, w):
    q_mask = skeleton[-1]
    actual_h = tuple(row.bit_count() for row in skeleton[:-1])
    options = [tuple(d for d in TYPES if d >= bare and (d != 5 or q_mask & (1 << i)))
               for i, bare in enumerate(actual_h)]
    seen = set()
    for degrees in product(*options):
        old = tuple(d - bare for d, bare in zip(degrees, actual_h))
        if sum(old) > 12 or sum(old) % 2:
            continue
        outside = 127 ^ q_mask
        d_out = sum(degrees[i] == 4 for i in vertices(outside))
        n_t = degrees.count(5)
        e = (12 - sum(old)) // 2
        slack = 2 - d_out - n_t - h * (w - 2) - 2 * e
        if slack < 0:
            continue
        if n_t and not any(degrees[i] == 3 for i in vertices(q_mask)):
            continue
        x_surplus = mask(i for i in range(7) if degrees[i] == 3 and old[i] >= 3)
        if sum(max(0, old[i] - 1) for i in vertices(outside)) + x_surplus.bit_count() > slack:
            continue
        typed_key = canonical(skeleton, distinguish=7, labels=(*degrees, 0))
        if typed_key in seen:
            continue
        seen.add(typed_key)
        yield degrees, old, slack, x_surplus


def aggregate_rows(skeleton, degrees, old):
    q_mask = skeleton[-1]
    for size in (2, 3, 4):
        width = 6 - size
        for group in combinations(range(7), size):
            support = mask(group)
            if not independent(skeleton, support) or any(old[p] > size for p in group):
                continue
            hits_q = (support & q_mask).bit_count()
            if hits_q > 2:
                continue
            delta = sum(degrees[p] - 2 for p in group)
            if delta + 2 - hits_q > 4:
                continue
            sigma = 2 - hits_q
            for p in vertices(127 ^ support):
                contacts = (skeleton[p] & support).bit_count()
                if contacts > 2:
                    break
                sigma += max(0, 2 - contacts - min(width, old[p]))
            else:
                if delta + sigma > 4:
                    continue
                forced = mask(p for p in group if old[p] == size)
                if forced.bit_count() > 2:
                    continue
                yield support, width, size - hits_q, forced


def aggregate_feasible(options, degrees, old, limit, outside, x_surplus):
    if not options:
        return False
    total_cap = outside.bit_count() + limit
    good = mask(v for v, d in enumerate(degrees) if d == 3)
    all_available = 0
    for support, *_ in options:
        all_available |= support
    if all_available != 127:
        return False

    def visit(left, least, counts, forced_counts, cost, wide_a, surcharge, has_narrow):
        if not left:
            return has_narrow and all(v >= max(1, x) for v, x in zip(counts, old))
        if any(v + left < max(1, x) for v, x in zip(counts, old)):
            return False
        for index in range(least, len(options)):
            support, width, use, forced = options[index]
            ns = surcharge | mask(v for v in vertices(forced & good) if old[v] + width > 4)
            covering = sum(max(0, max(1, old[i]) - counts[i] - bool(support & (1 << i)))
                           for i in vertices(outside))
            if cost + use + covering + ns.bit_count() > total_cap:
                continue
            if width == 4 and any(wide_a[v] >= 2 for v in vertices(support & good)):
                continue
            nf = tuple(v + bool(forced & (1 << i)) for i, v in enumerate(forced_counts))
            if any(v > x for v, x in zip(nf, old)):
                continue
            nc = tuple(v + bool(support & (1 << i)) for i, v in enumerate(counts))
            nw = tuple(v + bool(width == 4 and support & (1 << i)) for i, v in enumerate(wide_a))
            if visit(left - 1, index, nc, nf, cost + use, nw, ns, has_narrow or width < 4):
                return True
        return False

    zeros = (0,) * 7
    return visit(6, 0, zeros, zeros, 0, zeros, x_surplus, False)


def x_completions(base, quotas):
    def choose(left, quota, least):
        if not left:
            if not any(quota):
                yield ()
            return
        if sum(quota) > 2 * left:
            return
        for size in range(least[0], left + 1):
            if size >= 4 and (size, -1, -1) >= least:
                for rest in choose(left - size, quota, (size, -1, -1)):
                    yield ((size, -1, -1), *rest)
            for i in range(7):
                if not quota[i]:
                    continue
                for j in range(i, 7):
                    item = size, i, j
                    if item < least or not quota[j] or i == j and (size < 3 or quota[i] < 2):
                        continue
                    if size == 1 and base[i] & (1 << j):
                        continue
                    after = list(quota)
                    after[i] -= 1
                    after[j] -= 1
                    for rest in choose(left - size, tuple(after), item):
                        yield (item, *rest)

    for shape in choose(6, quotas, (1, -1, -1)):
        adj = [0] * 6 + [row << 6 for row in base]
        start = 0
        for size, i, j in shape:
            last = start + size - 1
            for k in range(start, last):
                link(adj, k, k + 1)
            if i < 0:
                link(adj, start, last)
            else:
                link(adj, start, i + 6)
                link(adj, last, j + 6)
            start += size
        assert all(row.bit_count() == 2 for row in adj[:6])
        assert tuple((row & XM).bit_count() for row in adj[6:13]) == quotas
        yield tuple(adj)


def local_domains(adj, options, degrees):
    domains = [[] for _ in X]
    for positive, width, _, _ in options:
        generic = positive << 6
        delta = sum(degrees[j] - 2 for j in vertices(positive))
        for x_support in combinations(X, width):
            xb = mask(x_support)
            support = xb | generic
            if any(adj[v] & support for v in x_support):
                continue
            crosses = tuple((adj[v] & support).bit_count() for v in vertices(ALL ^ support))
            if max(crosses) > 2 or sum(2 - d for d in crosses) + delta > 4:
                continue
            for mark in vertices(XM ^ xb):
                if adj[mark] & ~support:
                    continue
                domains[mark].append(support)
    return tuple(map(tuple, domains))



EXPECTED = {
    2: dict(generic=700, typed=218, aggregate=8, graphs=992),
    3: dict(generic=527, typed=54, aggregate=4, graphs=414),
}


def replay(h):
    w = 1 if h == 2 else 2
    if len(triangle_free_atlas(7)) != 107:
        raise ValueError("Expected 107 triangle-free graphs on seven vertices")
    counts = Counter()
    for skeleton in generic_skeletons(h):
        counts["generic"] += 1
        outside = 127 ^ skeleton[-1]
        for degrees, old, slack, x_surplus in typed_skeletons(skeleton, h, w):
            counts["typed"] += 1
            options = tuple(aggregate_rows(skeleton, degrees, old))
            if not aggregate_feasible(options, degrees, old, slack, outside, x_surplus):
                continue
            counts["aggregate"] += 1
            for adj in x_completions(skeleton, old):
                counts["graphs"] += 1
                if all(local_domains(adj, options, degrees)):
                    counts["local"] += 1
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("passive_degree", nargs="?", type=int, choices=tuple(EXPECTED))
    args = parser.parse_args()
    modes = (args.passive_degree,) if args.passive_degree is not None else EXPECTED
    for h in modes:
        counts = replay(h)
        if counts != EXPECTED[h]:
            raise ValueError(f"{h}: expected {EXPECTED[h]}, found {dict(counts)}")
        print(h, json.dumps(dict(counts), sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
