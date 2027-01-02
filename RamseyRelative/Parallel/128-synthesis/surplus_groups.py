"""Local tests for SurplusGroups.md. No Ramsey graph search."""
from itertools import combinations
from fractions import Fraction
from coded_veto import subsets, switches


def construction(reps, surplus):
    # B is a pentagon with independent anchors 0,2. D is 1,3,4.
    n = reps*2+surplus*2
    u = n-surplus
    rows, edges = [], []
    for j in range(reps):
        lo = set(range(2*reps, 2*reps+surplus))
        hi = set(range(2*reps+surplus, n))
        rows.extend([{2*j, 2*j+1} | lo, {2*j+1} | lo, {2*j} | hi])
        edges.append({3*j+1, 3*j+2})
    assert all(not rows[i] & rows[j] for i, j in edges)
    for selected in subsets(len(rows)):
        if not selected or any(e <= selected for e in edges):
            continue
        positions = set().union(*(rows[i] for i in selected))
        assert len(positions) >= surplus+len(selected)
        assert n-len(positions)+len(selected) <= u
    return u, n, rows, edges


def host():
    u, n, rows, edges = construction(1, 1)
    blocks = 2  # The rank argument is independent of the number of blocks.
    m = blocks*n
    options = [set(t) for b in range(blocks)
               for t in combinations(range(n*b, n*(b+1)), u)]
    f = len(options)
    tree = switches(list(range(f)))
    level = []
    for chosen in subsets(f):
        labels = set(range(m))
        for i in chosen:
            labels &= options[i]
        score = len(chosen)+sum(not (chosen & a and chosen & b) for a, b in tree)
        assert score == f-1+bool(chosen)
        level.append((labels, score))
    cap = m*f+u
    bstar = n//(n-u+1)
    groups = [set(range(i*(n-u+1), (i+1)*(n-u+1))) for i in range(bstar)]
    traces = []
    for t in subsets(m):
        size = len(t)+m*max(score for labels, score in level if t <= labels)
        d = cap-size
        assert d >= 0
        if not d:
            traces.append(t)
        hit = {v % n for v in t}
        assert len(hit) >= u-d
        assert sum(not a & hit for a in groups) <= d
        for j in subsets(len(rows)):
            if not any(e <= j for e in edges) and all(not hit & rows[i] for i in j):
                assert len(j) <= d
    assert traces == options
    for z in subsets(n):
        assert min(len(z & t) for t in options[:f//blocks]) == max(0, len(z)-(n-u))


def deletion():
    # Greedy order statistic and the integer inequality behind (8).
    for n in (1, 2, 3, 7, 25):
        for degree in range(4*n+1):
            cost = max(0, 1-Fraction(n, degree+1))
            assert (4*n-2)*cost <= degree
            assert cost == Fraction(sum(t >= n for t in range(degree+1)), degree+1)
        size = 2*n
        # Complete graph: deleting down to n points is necessary and sufficient.
        assert size*(size-1)//2 == (2*n-1)*(size-n)


if __name__ == '__main__':
    for reps in (1, 2, 4):
        for surplus in (0, 1, 3, 7):
            construction(reps, surplus)
    host()
    deletion()
    print("Repeated palettes, switch traces, group quotas and deletion bound passed.")
