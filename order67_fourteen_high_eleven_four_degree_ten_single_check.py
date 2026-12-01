"""Independent high-projection replay for a sole six-spoke degree-ten high."""

from collections import Counter
from itertools import combinations
import json
import sys


D = 0
P = (1, 2)
A = (3, 4, 5, 6)
S = P + A
W = tuple(range(7, 14))
H = tuple(range(14))
ALL = (1 << len(H)) - 1
FLOORS = {9: 52, 10: 63, 11: 74}
PAIR_TYPES = tuple(combinations(S, 2))
BITS = tuple(1 << i for i in H)
IDS = tuple(tuple(i for i in H if m & BITS[i]) for m in range(ALL + 1))


def columns(needed):
    """Use the multiplicity of each of the 15 possible pair columns."""
    remaining = list(needed)

    def assign(i, out):
        if not any(remaining):
            yield out
            return
        if i == len(PAIR_TYPES):
            return
        a, b = PAIR_TYPES[i]
        maximum = min(remaining[a], remaining[b])
        for multiplicity in range(maximum + 1):
            remaining[a] -= multiplicity
            remaining[b] -= multiplicity
            if not any(remaining[j] and not any(j in pair for pair in PAIR_TYPES[i+1:]) for j in S):
                yield from assign(i + 1, out + (PAIR_TYPES[i],) * multiplicity)
            remaining[a] += multiplicity
            remaining[b] += multiplicity

    yield from assign(0, ())


def graphs(p_neighbors):
    old = P[:p_neighbors] + A[:4-p_neighbors]
    needed = tuple((5 if i in P else 2 if i in A else 0) - int(i in old) for i in range(7))

    def connect(adj, u, v):
        adj[u] ^= BITS[v]
        adj[v] ^= BITS[u]

    for col in columns(needed):
        assert len(col) == len(W)
        adj = [0] * len(H)
        for v in old:
            connect(adj, D, v)
        for w, pair in zip(W, col):
            for u in pair:
                connect(adj, w, u)

        eligible = tuple((u, v) for u, v in combinations(W, 2) if not adj[u] & adj[v])

        def interiors(i):
            if i == len(eligible):
                yield tuple(adj)
                return
            yield from interiors(i + 1)
            u, v = eligible[i]
            if adj[u] & adj[v]:
                return
            connect(adj, u, v)
            yield from interiors(i + 1)
            connect(adj, u, v)

        yield interiors(0)


def limits(adj, bare_degree, low_degree, mark, n, support, r):
    """Test necessary raw, marked and ordinary local budgets."""
    selected = IDS[support]
    bare_sum = 5 * (n - len(selected)) + sum(bare_degree[v] for v in selected)
    E = max(0, r + (adj[mark] & support).bit_count() - 2)
    floor = FLOORS[n]
    if bare_sum - E < floor:
        return False

    marked = 5 * (n - len(selected)) + sum(low_degree[v] for v in selected) + 2 - r
    for v in IDS[ALL ^ (support | BITS[mark])]:
        d = (adj[v] & support).bit_count()
        marked += min(d, 2)
        E += max(0, d - 2)
    ordinary = E + 4 * int(bool(support & BITS[D]))
    return bare_sum - E >= floor and marked >= floor and ordinary <= 17*n - 134


def reaches_terminal(adj, bare_degree, low_degree, mark):
    """Enumerate projected one-step appends and private-pair swaps."""
    seen = set()

    def visit(n, support, r):
        key = n, support, r
        if key in seen:
            return False
        seen.add(key)
        if limits(adj, bare_degree, low_degree, mark, n, support, r):
            return True
        if n == 11:
            return False

        outside = IDS[ALL ^ (support | BITS[mark])]

        def next_step(kept, retained, maximum, deleted=None):
            if visit(n + 1, kept, retained):
                return True
            eligible = tuple(v for v in outside if not adj[v] & kept and (
                deleted is None or v != D or adj[D] & BITS[deleted]
            ))
            for v in eligible:
                if visit(n + 1, kept | BITS[v], retained):
                    return True
            if maximum == 2:
                for v, w in combinations(eligible, 2):
                    if not adj[v] & BITS[w] and visit(n + 1, kept | BITS[v] | BITS[w], retained):
                        return True
            return False

        return (next_step(support, r, 1)
                or n > support.bit_count() and next_step(support, max(0, r - 1), 2)
                or any(next_step(support ^ BITS[v], r, 2, v) for v in IDS[support]))

    return visit(bare_degree[mark], adj[mark], low_degree[mark])


def replay(p_neighbors, extra_grade_tens):
    stats = Counter(cuts=0, graphs=0, eligibleGraphs=0, placed=0, pass_p=0, fixedPassed=0)
    bare = [10 if u in (D,) + P else 9 for u in H]
    for completions in graphs(p_neighbors):
        stats['cuts'] += 1
        for adj in completions:
            stats['graphs'] += 1
            degrees = tuple(x.bit_count() for x in adj)
            warm = [w for w in W if degrees[w] >= 5]
            if len(warm) >= extra_grade_tens:
                stats['eligibleGraphs'] += 1
            for extra in combinations(warm, extra_grade_tens):
                for w in extra:
                    bare[w] = 10
                low = tuple(b - d for b, d in zip(bare, degrees))
                stats['placed'] += 1
                if all(reaches_terminal(adj, bare, low, p) for p in P):
                    stats['pass_p'] += 1
                    if all(reaches_terminal(adj, bare, low, v) for v in A + extra):
                        stats['fixedPassed'] += 1
                for w in extra:
                    bare[w] = 9
    return stats


if __name__ == '__main__':
    scopes = {
        (): (1,),
        ('--five-grade-ten',): (2,),
        ('--six-through-ten',): tuple(range(3, 8)),
    }
    try:
        extras = scopes[tuple(sys.argv[1:])]
    except KeyError:
        raise SystemExit("Usage: checker.py [--five-grade-ten | --six-through-ten]") from None
    expected = {
        1: (
            (21, 5241, 3768, 4686, 0, 0),
            (28, 7438, 4875, 6007, 71, 0),
            (56, 45911, 30173, 45273, 282, 0),
        ),
        2: (
            (21, 5241, 918, 918, 0, 0),
            (28, 7438, 1132, 1132, 0, 0),
            (56, 45911, 10883, 21121, 340, 0),
        ),
    }
    no_placements = ((21, 5241, 0, 0, 0, 0), (28, 7438, 0, 0, 0, 0))
    higher_counts = [
        (2911, 8423, 0),
        (905, 3103, 40),
        (307, 807, 0),
        (91, 109, 4),
        (3, 3, 0),
    ]
    for extra, (graph_count, placed, pass_p) in enumerate(higher_counts, 3):
        expected[extra] = (*no_placements, (56, 45911, graph_count, placed, pass_p, 0))
    for extra in extras:
        for q in range(3):
            stats = replay(q, extra)
            case = {"pq": q} if extra <= 2 else {"gradeTen": extra + 3, "pq": q}
            print(json.dumps({**case, **stats}), flush=True)
            recorded = tuple(stats[field] for field in (
                "cuts", "graphs", "eligibleGraphs", "placed", "pass_p", "fixedPassed",
            ))
            assert recorded == expected[extra][q]
