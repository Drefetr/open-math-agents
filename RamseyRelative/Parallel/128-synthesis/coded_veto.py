"""Small regressions for CodedVeto, standard library only."""
from itertools import combinations, product


def words(p):
    return [((1 << i) - 1) ^ mask for mask in (0, (1 << p) - 1)
            for i in range(p)]


def check_quota():
    # Three groups spend one unit each on a single two-unit trace.
    # The first two may share one ticket via their exclusion edge.
    groups = [[0, 1], [0, 1, 1], [0, 1, 1, 1]]
    # 0 denotes a constant column, 1 a split.
    for edges in ([], [(0, 1)]):
        tickets = [{0, 1}, {2}] if edges else [{0}, {1}]
        kept = [g if any(i in t for t in tickets) else g[1:]
                for i, g in enumerate(groups)]
        weights = list(map(len, kept))
        scores = []
        for a in subsets(3):
            if any(set(e) <= a for e in edges):
                continue
            assert sum(kept[i].count(0) for i in a) <= 2
            scores.append(sum(weights[i] for i in a))
        assert max(scores) >= sum(w/(1+sum(i in e for e in edges))
                                  for i, w in enumerate(weights))


def check_words():
    for p in range(1, 9):
        code = words(p)
        assert len(set(code)) == 2*p
        for face in product((-1, 0, 1), repeat=p):
            b = p - face.count(-1)
            if b:
                z = sum(all(a < 0 or (x >> i) & 1 == a
                            for i, a in enumerate(face)) for x in code)
                assert z <= p+1-b


def subsets(n):
    return [set(i for i in range(n) if x >> i & 1) for x in range(1 << n)]


def switches(options):
    if len(options) < 2:
        return []
    a, b = options[:len(options)//2], options[len(options)//2:]
    return [(set(a), set(b))] + switches(a) + switches(b)


def check_control(u, g):
    p = u-1
    m = 2*p*g
    opts = [set(o) for i in range(g)
            for o in combinations(range(2*p*i, 2*p*(i+1)), u)]
    f = len(opts)
    tree = switches(list(range(f)))
    # Enumerate option choices in one physical level. Switch edges are disjoint.
    choices = []
    for chosen in subsets(f):
        available = set(range(m))
        for i in chosen:
            available &= opts[i]
        size = len(chosen) + sum(not (chosen & l and chosen & r) for l, r in tree)
        assert size == f-1+bool(chosen)
        choices.append((available, size))
    traces = subsets(m)
    rank = [len(s)+m*max(v for a, v in choices if s <= a) for s in traces]
    c = max(rank)
    assert rank[0] == m*f == c-u
    assert [s for s, v in zip(traces, rank) if v == c] == opts
    code = words(p)*g
    rows = [{i for i, x in enumerate(code) if (x >> j) & 1 == b}
            for j in range(p) for b in range(2)] + [set(range(m))]
    for s, v in zip(traces, rank):
        b = sum(len({x >> j & 1 for i, x in enumerate(code) if i in s}) == 1
                for j in range(p))
        actual = max(len(a) for a in subsets(len(rows))
                     if all(not (s & rows[i]) for i in a)
                     and all(not {2*j, 2*j+1} <= a for j in range(p)))
        assert actual == (b if s else u)
        assert actual + v <= c
    for y in traces:
        loss = c-max(v for s, v in zip(traces, rank) if not s & y)
        assert loss*g <= len(y)


def check_arbitrary(u, m, n):
    # A counterexample of order >= n would restrict to one of order n.
    # Rows are unordered up to relabelling the sites. Extra edges only help.
    from itertools import combinations_with_replacement
    possible = [s for s in subsets(m) if len(s) >= m-u+1]
    for rows in combinations_with_replacement(possible, n):
        allowed = [(i, j) for i, j in combinations(range(n), 2)
                   if not rows[i] & rows[j]]
        # No three permissible rows are disjoint for these parameters.
        assert all(not all(e in allowed for e in combinations(t, 2))
                   for t in combinations(range(n), 3))
        assert any(len(a)+min(u, m-len(set().union(*(rows[i] for i in a)))) > u
                   for a in subsets(n) if a and
                   all(e not in allowed for e in combinations(sorted(a), 2)))


if __name__ == "__main__":
    check_quota()
    check_words()
    check_control(2, 5)
    check_control(3, 2)
    check_arbitrary(2, 2, 4)
    check_arbitrary(3, 4, 6)
    check_arbitrary(3, 5, 4)
    print("CodedVeto checks passed")
