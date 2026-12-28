"""Joint component constraints and genuine lower-trace attachments. Python 3.10+."""
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'Bipartite'))
import example_host


def deficiency():
    # Three independent bits, vertex zero fixed. A vector records differences
    # on all six unordered pairs. Projection dimension = graphic rank.
    pairs = list(combinations(range(4), 2))
    differences = set()
    for assignment in range(0, 16, 2):
        v = sum((((assignment >> i) ^ (assignment >> j)) & 1) << k
                for k, (i, j) in enumerate(pairs))
        differences.add(v)
    assert len(differences) == 8
    ranks = {s: len({d & s for d in differences}).bit_length()-1
             for s in range(64)}
    # Each clause is the disjunction of one or two signed edges.
    atoms = list(product(range(6), range(2)))
    clauses = []
    for size in (1, 2):
        for q in combinations(atoms, size):
            mask = sum(1 << i for i in {i for i, _ in q})
            solutions = {d for d in differences if any((d >> i) & 1 == s for i, s in q)}
            clauses.append((mask, solutions))
    total = reduced = empty = rejected = extensions = 0
    for n in (1, 2, 3):
        for group in combinations(clauses, n):
            records = [(0, 0, differences)]
            for mask, good in group:
                records += [(k+1, s | mask, sat & good) for k, s, sat in records]
            delta = max(k-ranks[s] for k, s, sat in records)
            whole = records[-1][-1]
            total += 1
            rejected += not whole
            reduced += any(k < n and k-ranks[s] == delta for k, s, sat in records)
            empty += delta == 0
            for k, s, sat in records:
                if k-ranks[s] == delta:
                    assert {d & s for d in sat} == {d & s for d in whole}
                    extensions += 1
    print('Systems, reducible, zero deficiency, unsatisfiable, maximizing subfamilies',
          total, reduced, empty, rejected, extensions)


def feasible(rows, i_set, j_set, selected):
    # Enumerate both independently selected colour classes on the induced
    # support. Isolates may use both colours.
    left = {rows[0][i] for i in i_set}
    right = {rows[1][i] for i in j_set}
    if len(left) < 2 or not right:
        return False
    # Use proper two-colourings on the crown. An isolated left vertex can
    # instead be duplicated, without affecting any other constraint.
    if any(not selected(x) & right for x in left):
        return True
    for a in range(1, 2**len(left)-1):
        red = {x for k, x in enumerate(sorted(left)) if a >> k & 1}
        blue = left - red
        if all(not (selected(y) & red and selected(y) & blue) for y in right):
            return True
    return False


def fixture(t):
    # The earlier constructor checks the whole host, but has no return value.
    # Read its final locals on return without changing any input or source.
    state = {}
    def capture(frame, event, arg):
        if event == 'return' and frame.f_code is example_host.host.__code__:
            state.update(frame.f_locals)
    before = sys.getprofile()
    try:
        sys.setprofile(capture)
        example_host.host(3, twins=t)
    finally:
        sys.setprofile(before)
    return state


def attachments(t):
    g = fixture(t)
    colour, nbr, P = g['colour'], g['nbr'], g['P']
    bags, order, b = g['bags'], g['ordinary'], g['b']
    count = success = 0
    for d, s in product(range(2), repeat=2):
        def row(w):
            return {u for u in nbr[w] & P if colour(u, w) in (-1, s)}
        def free(q):
            return all(not row(u) & q for u in q)
        a, ap = (row(i) for i in g['shores'][d])
        h, guards = g['data'][1-d]
        H = {h[u, s ^ j, j] for u, j in product(range(2), repeat=2)}
        assert H <= a | ap
        for u, j in product(range(2), repeat=2):
            x = h[u, s ^ j, j]
            assert row(x) & H == {h[1-u, 1 ^ s ^ j, 1-j]}
        R, B = order[d], order[1-d]
        assert len(R) == len(B) == 5
        assert set(R) <= a | ap and not set(B) & (a | ap)
        for i, j in product(range(5), repeat=2):
            assert not row(R[i]) & H and not row(B[j]) & H
            assert (R[i] in row(B[j])) == (i != j)
        assert free(set(R)) and free(set(B))
        packed = []
        for bag in bags:
            for e in range(2):
                loc, guard = g['data'][e]
                top = g['neutral'][e] | set(guard.values()) | g['finish'](e, bag) | {
                    loc[s, i, j] for i, j in example_host.slots}
                assert len(top) == b and free(top)
                if e == d:
                    assert top & H == set() and set(R) <= top
                    assert top - (a | ap) == bag
                    packed.append(top)
                else:
                    assert len(top & H) == 2 and set(B) <= top
                    lower = top - H
                    assert len(lower) == b-2 and not lower & (a | ap)
        y, t0 = sorted(bags[1])[:2]
        v = {min(bags[0]), min(bags[2])}
        for i, j in product(range(32), repeat=2):
            I = {k for k in range(5) if i >> k & 1}
            L = {k for k in range(5) if j >> k & 1}
            predicted = len(I) >= 2 and (len(L) == 1 and L <= I or len(I) == 2 and I == L)
            assert feasible((R,B), I, L, row) == predicted
            count += 1
            if not predicted:
                continue
            success += 1
            U = {h[u, s, 0] for u in range(2)}
            W = {h[u, s ^ 1, 1] for u in range(2)}
            # Match colour to index when there are two opposite points.
            if len(L) == 1:
                k, = L
                U |= {R[k], B[k]}
                W |= {R[x] for x in I if x != k}
            else:
                k, ell = sorted(I)
                U |= {R[k], B[k]}
                W |= {R[ell], B[ell]}
            site_rows = [a, {y}, ap, U, v, W, {t0}]
            assert all(free(z) for z in site_rows)
            assert all(not site_rows[r] & site_rows[w] for r, w in
                       [(0,1),(1,2),(0,4),(2,4),(1,6),(3,4),(4,5),(5,6),(6,3)])
            assert all(top & U and top & W for top in packed)
    print('Bag size, orientation/support tests, feasible', t, count, success)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    deficiency()
    for t in (2, 3):
        attachments(t)
