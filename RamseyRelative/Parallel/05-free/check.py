"""Finite controls for README.md and Two.md. Run with assertions enabled."""

from itertools import combinations, product

assert __debug__
SITES = "xyzuvwt"
EDGES = "xy yz xv zv yt uv vw wt tu".split()


def subsets(seq):
    seq = tuple(seq)
    for k in range(len(seq) + 1):
        for part in combinations(seq, k):
            yield frozenset(part)


def independent(s, edges):
    return not any(i in s and j in s for i, j in edges)


def graph_controls():
    for n in (3, 4, 5):
        p = frozenset(range(n))
        for edges in subsets(combinations(p, 2)):
            if any(all(e in edges for e in combinations(tri, 2))
                   for tri in combinations(range(n), 3)):
                continue
            rows = [s for s in subsets(p) if independent(s, edges)]
            b = max(map(len, rows))
            if b >= 3:
                yield p, edges, rows, b


SITE_SETS = [s for s in subsets(SITES) if independent(s, EDGES)]
assert {s for s in SITE_SETS if len(s) >= 2} == {
    frozenset(word) for word in (
        "xz xu xw xt yu yv yw zu zw zt uw vt "
        "xzu xzw xzt xuw yuw zuw xzuw"
    ).split()
}


def hits(row, traces):
    return all(row & i for i in traces)


SITE_ALPHA = {
    available: max(len(s) for s in SITE_SETS if s <= available)
    for available in subsets(SITES)
}


def cap_test(rows, b, assignment):
    # For each independent exterior set, take a largest available site set.
    for i in reversed(rows):
        if len(i) + 4 <= b + 1:
            break
        available = frozenset(s for s, r in zip(SITES, assignment, strict=True)
                              if not r & i)
        if len(i) + SITE_ALPHA[available] > b + 1:
            return False
    return True


def direct(rows, b, assignment):
    d = dict(zip(SITES, assignment, strict=True))
    assert all(r in rows for r in assignment)
    assert not any(d[i] & d[j] for i, j in EDGES)
    return cap_test(rows, b, assignment)


def components(support, edges):
    parts = []
    left = set(support)
    while left:
        start = left.pop()
        colour = {start: 0}
        queue = [start]
        for x in queue:
            for y in support:
                if tuple(sorted((x, y))) not in edges:
                    continue
                if y not in colour:
                    colour[y] = 1 - colour[x]
                    queue.append(y)
                    left.remove(y)
                elif colour[y] == colour[x]:
                    return None
        row = frozenset(i for i in colour if not colour[i])
        other = frozenset(colour) - row
        parts.append((row, other or row))
    return parts


def supports(p, edges, both, joint):
    # Iterate over all bipartite supports and valid component flips.
    for support in subsets(p):
        if not hits(support, joint):
            continue
        parts = components(support, edges)
        if parts is None:
            continue
        for bits in product((0, 1), repeat=len(parts)):
            x, z = (frozenset().union(*(pair[bit ^ flip] for pair, bit
                                        in zip(parts, bits, strict=True)))
                    for flip in (0, 1))
            if hits(x, both) and hits(z, both):
                return True
    return False


def maximal(rows, allowed, both, joint):
    choices = [r for r in rows if r <= allowed and hits(r, both)]
    misses = [{i for i in joint if not r & i} for r in choices
              if not any(r < other for other in choices)]
    return any(a.isdisjoint(c) for a in misses for c in misses)


def residual_controls():
    count = assignments = good = 0
    # All fixed five-tuples through three labels, plus every five-tuple
    # on four labels with Y,V respecting the necessary size bounds.
    for p, edges, rows, b in graph_controls():
        if len(p) > 4:
            continue
        top, near, low = ([i for i in rows if len(i) == b - d] for d in range(3))
        for y, v in product(rows, repeat=2):
            if len(p) == 4 and (len(y) > b - 2 or len(v) > b - 3):
                continue
            for u, w, t in product(rows, repeat=3):
                if (u | w) & (v | t) or y & t:
                    continue
                k = u | w
                count += 1
                base = (all(hits(r, top) for r in (k, y | u, y | w, y | v, v | t))
                        and hits(k | y, near))
                both = [i for i in top if not i & u or not i & w or not i & t]
                both += [i for i in near if not i & k]
                joint = top + [i for i in near if not i & u or not i & w or not i & t]
                joint += [i for i in low if not i & k]
                allowed = p - (y | v)
                possible = False
                for x, z in product([r for r in rows if r <= allowed], repeat=2):
                    assignments += 1
                    passed = cap_test(rows, b, (x, y, z, u, v, w, t))
                    assert passed == (base and hits(x, both) and hits(z, both)
                                      and hits(x | z, joint))
                    possible |= passed
                assert possible == (base and supports(allowed, edges, both, joint))
                assert possible == (base and maximal(rows, allowed, both, joint))
                good += possible
    print(f"residual: fixed={count}, assignments={assignments}, feasible={good}")


def one_pivot():
    tested = ordinary = nested = 0
    for p, edges, rows, b in graph_controls():
        top, near = ([i for i in rows if len(i) == b - d] for d in range(2))
        trans = [i for i in rows if hits(i, top)]
        for d, f in product(trans, repeat=2):
            if d & f or not hits(d | f, near):
                continue
            for a, c in product(trans, repeat=2):
                if a & f or c & d or not all(hits(i, near) for i in (a | c, a | d, c | f)):
                    continue
                tested += 1
                if not f - c and d - a:
                    # Work with local aliases so the outer loop never changes.
                    aa, cc, dd, ff = c, a, f, d
                else:
                    aa, cc, dd, ff = a, c, d, f
                if ff - cc:
                    ordinary += 1
                else:
                    nested += 1
                q = min((ff - cc) or ff)
                n = frozenset(j for j in p if tuple(sorted((q, j))) in edges)
                assert direct(rows, b, (aa, ff, n, cc, frozenset(), {q}, dd))
    print(f"pivot: tuples={tested}, ordinary={ordinary}, nested={nested}")


def three_pivots():
    tested = admissible = 0
    for p, edges, rows, b in graph_controls():
        top = [i for i in rows if len(i) == b]
        trans = [i for i in rows if hits(i, top)]
        nb = {x: frozenset(y for y in p if tuple(sorted((x, y))) in edges)
              for x in p}
        for left, right in product(trans, repeat=2):
            if left & right:
                continue
            tested += 1
            free = p - (left | right)
            for a in free:
                if nb[a] & left:
                    continue
                for d, e in combinations(free - nb[a] - {a}, 2):
                    if d in nb[e] or (nb[d] | nb[e]) & right:
                        continue
                    assignment = ({a, d, e}, left, nb[a] | {d, e}, nb[d] | {a, e},
                                  frozenset(), nb[e] | {a, d}, right)
                    assert direct(rows, b, assignment)
                    admissible += 1
    print(f"three pivots: pairs={tested}, constructions={admissible}")


def gadgets():
    for selected in subsets(range(9)):
        loss = sum(i in selected and any(j < i for j in selected)
                   for i in range(1, 9))
        assert loss == max(0, len(selected) - 1)
    cycle = [(i, (i + 1) % 6) for i in range(6)]
    for excluded in subsets(range(3)):
        remain = [i for i in range(6) if i % 3 not in excluded]
        alpha = max(len(s) for s in subsets(remain) if independent(s, cycle))
        assert 3 - alpha == (0, 1, 1, 3)[len(excluded)]
    for d in range(3):
        parity_leaves = [(d + 1 + i % 2) % 3 for i in range(6)]
        for i, j in ((0, 3), (2, 5), (4, 1)):
            assert abs(i - j) > 1 and i % 2 != j % 2
            assert set((parity_leaves[i], parity_leaves[j])) == set(range(3)) - {d}
    print("gadgets: 512 prefix subsets, 8 token subsets, 9 path contacts")


if __name__ == "__main__":
    gadgets()
    residual_controls()
    one_pivot()
    three_pivots()
