"""Checks for TraceCore.md. Use with assertions enabled."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb


def lemma(a, h, p, z, D):
    # Use 3 as an upper bound on e.
    b = p**z
    return 3*(z*a*D+1)*sum(comb(a, i)*(b-1)**(a-i)
                           for i in range(h+1)) <= b**a


def peel(rows, a, D):
    left = set(range(len(rows)))
    low, saved, history = set(), {}, []
    while True:
        loads = Counter(v for i in left for block in rows[i] for v in block)
        low.update(v for v in loads if loads[v] <= D)
        dropped = set()
        for i in left:
            free = [b for b in rows[i] if b <= low]
            if len(free) >= a:
                saved[i] = free[:a]
                dropped.add(i)
        if not dropped:
            return set(loads)-low, saved, history
        history.append(dropped)
        left -= dropped


def certify(rows, colours, a, h, D, U, saved, fixed):
    work = saved.copy()
    unresolved = set()
    for i, row in enumerate(rows):
        if i in saved:
            continue
        live = [b for b in row if all(fixed[v] == colours[i] for v in b & U)]
        if sum(b <= U for b in live) > h:
            continue
        if len(live) >= a:
            work[i] = live[:a]
        else:
            unresolved.add(i)
            assert sum(any(fixed[v] != colours[i] for v in b & U)
                       for b in row) >= len(row)-a+1
    uses = Counter(v for items in work.values() for b in items for v in b-U)
    assert max(uses.values(), default=0) <= D
    # At D=1 all saved variables can simply be assigned to the requester.
    assert D == 1
    solution = dict(fixed)
    for i, items in work.items():
        for b in items:
            for v in b-U:
                solution[v] = colours[i]
    for i, row in enumerate(rows):
        if i not in unresolved:
            assert sum(all(solution.get(v) == colours[i] for v in b)
                       for b in row) > h
    return unresolved


def check_mixed():
    # Abstract projected demands. Lift each disjoint block to fresh copies
    # so the actual local lemma inequality holds, even for pairs.
    base = [['ij', 'k', 'l'], ['l', 'm', 'a'],
            ['ad', 'be', 'cf'], ['ag', 'bh', 'cn']]
    n = 96
    rows = [[{(v, j) for v in block} for block in row for j in range(n)]
            for row in base]
    a, h = 2*n, 4
    assert lemma(a, h, 2, 2, 1)
    U, saved, history = peel(rows, a, 1)
    assert history == [{0}, {1}] and U == set(product('abc', range(n)))
    for choices in product(range(2), repeat=3):
        fixed = {(v, j): choices['abc'.index(v)] for v, j in U}
        failed = certify(rows, [0, 1, 0, 1], a, h, 1, U, saved, fixed)
        assert failed == {2+int(sum(choices) < 2)}
    fixed = {(v, j): j % 2 for v, j in U}
    assert certify(rows, [0, 1, 0, 1], a, h, 1, U, saved, fixed) == {2, 3}


def check_pure():
    # A high-load point can be assigned deterministically if every
    # remaining record agrees. Low-load partners stay independent.
    rows = [[{'common', i}, {('private', i)}] for i in range(8)]
    use = Counter(v for row in rows for b in row for v in b)
    high = {v for v in use if use[v] > 1}
    assert high == {'common'}
    colours = [0]*len(rows)
    fixed = {v: {colours[i] for i, row in enumerate(rows)
                 if any(v in b for b in row)} for v in high}
    assert fixed == {'common': {0}}
    assert all(use[v] <= 1 for v in set(use)-high)


def check_control():
    r = 96
    t = r//8
    assert lemma(r, t-1, 2, 1, 2)
    # Check the path contribution for every pair of endpoint states.
    for x, y in product(range(2), repeat=2):
        assert max(i+j for i, j in product(range(2), repeat=2)
                   if not (i*x or j*y or i*j)) == 1-x*y
    for g in (2, 7, 10**15):
        N = r*g
        # Concentrate each colour on half of each group. The argument
        # maximizes after subtracting the common path contribution.
        for taken in range(t+1):
            owned = r//2 if taken else 0
            best = max(1+N-r, N-g*owned, N-owned)
            assert best+taken <= N
        assert N-(1+N-r) == r-1
        if g <= 7:
            rows = [[{(i, j)} for j in range(r)] for i in range(g)]*2
            U, saved, _ = peel(rows, r, 2)
            assert not U and len(saved) == 2*g
        else:
            # The raw sum of failure probabilities exceeds one.
            tail = Fraction(sum(comb(r, i) for i in range(t)), 2**r)
            assert 2*g*tail > 1


if __name__ == "__main__":
    check_mixed()
    check_pure()
    check_control()
    print("Retirement cascade, mixed pairs, assignments and selector control passed.")
