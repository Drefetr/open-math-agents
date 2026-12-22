"""Finite necessary high-support conditions, eight X, g=3, m=0, some XIII."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
import sys

X = tuple(range(8))
A = 0
LOWER = (8, 9, 10)
GEN = (11, 12, 13)
XM = (1 << 8) - 1
LO = sum(1 << i for i in LOWER)
ALL = (1 << 14) - 1


def mask(vertices):
    return sum(1 << x for x in vertices)


def vertices(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length() - 1
        bits ^= bit


DEGREE_ROWS = [tuple(combinations(range(6), i)) for i in range(4)]


def cut_projections(mode, j):
    u = tuple(range(1, 6 - mode))
    outside_x = tuple(range(6 - mode, 8))
    left = u + LOWER[j:] + (GEN[:1] if mode else ())
    right = (A,) + outside_x + GEN[mode:]
    # Isolated J are in the selected side but need no edge rows.
    degree_left = 2 * len(u) + len(LOWER[j:])
    for p_h in (range(1, 4) if mode else (0,)):
        total = degree_left + p_h
        slack = total - 12 + (0 if mode else 1)
        sig_cap = 1 - mode
        if slack < 0:
            continue
        domains = [(2,)] + [range(2 - sig_cap, 3)] * len(outside_x)
        domains += [range(2 - sig_cap, 3 + slack)] * (3 - mode)
        for target in product(*domains):
            if sum(target) != total:
                continue
            shortage = sum(max(0, 2 - x) for x in target[1:])
            excess = sum(max(0, x - 2) for x in target[1:])
            if shortage > sig_cap or excess > slack:
                continue
            for x_rows in combinations_with_replacement(DEGREE_ROWS[2], len(u)):
                remain = list(target)
                for row in x_rows:
                    for col in row:
                        remain[col] -= 1
                if min(remain) < 0:
                    continue
                for p_row in DEGREE_ROWS[p_h]:
                    unused = [remain[k] - int(k in p_row) for k in range(6)]
                    if min(unused) < 0:
                        continue
                    v_rows = tuple((k,) for k, n in enumerate(unused) for _ in range(n))
                    assert len(v_rows) == len(LOWER) - j
                    rows = x_rows + v_rows + ((p_row,) if mode else ())
                    adj = [0] * 14
                    for i, row in zip(left, rows):
                        for k in row:
                            neighbor = right[k]
                            adj[i] |= 1 << neighbor
                            adj[neighbor] |= 1 << i
                    generic_right = GEN[mode:]
                    weak = [i for i in outside_x if adj[i].bit_count() == 1]
                    assert len(weak) <= 1
                    feasible_edges = [e for e in combinations(generic_right, 2)
                                      if not (adj[e[0]] & adj[e[1]])]
                    extra = [[(w, q) for q in generic_right if not adj[w] & adj[q]]
                             for w in weak]
                    for picked in product(*extra):
                        for bits in range(1 << len(feasible_edges)):
                            inner = picked + tuple(e for k, e in enumerate(feasible_edges)
                                                   if bits & 1 << k)
                            if len(inner) == 3 and not picked:
                                continue
                            high = adj.copy()
                            for i, k in inner:
                                high[i] |= 1 << k
                                high[k] |= 1 << i
                            yield tuple(high), mask(u + LOWER + (GEN[:1] if mode else ())), p_h


def profile_rows(j):
    vs = LOWER[j:]
    profiles = [(12, 6, (), (), None, 0), (13, 5, LOWER, (), None, 0)]
    profiles += [(13, 6, sub, (), None, 0) for sub in combinations(LOWER, 2)]
    profiles += [(13, 4, LOWER, (p,), 7, 0) for p in GEN]
    if j == 0:
        profiles += [(12, 5, (), (p,), 7, 1) for p in GEN]
        profiles += [(12, 4, (v,), (p,), 6, 1) for v in vs for p in GEN]
    rows = []
    for n, x, lower, pos, fixed_c, known_pure in profiles:
        for xs in combinations(X, x):
            holders = xs + lower + pos
            support = mask(holders)
            lower_grade = sum(8 + (v in vs) for v in lower)
            fixed_grade = 10 * x + lower_grade
            required_c = fixed_c if pos else 8
            delta = 8 - required_c
            pure = mask(pos) if known_pure else 0
            grade_needed = (60 if n == 12 else 75) - fixed_grade
            ea = (4 if n == 12 else 1) - delta
            f = (2 if n == 12 else 4) + delta
            cover = (27 + 2 * x) if n == 12 else (20 + x)
            rows.append((n, support, holders, pos, required_c, grade_needed,
                         ea, f, cover, pure))
    return tuple(rows)


def graph_options(adj, modes, root_support, root_mode, p_h):
    """Generate optimistic options. Candidate generic labels may differ between options."""
    h = tuple(x.bit_count() for x in adj)
    opts = [[] for _ in X]
    unrestricted_generic_c = (8,) * 11 + tuple(min(7 - (h[i] == 4), 11 - h[i]) for i in GEN)
    # At a deficit-one root the fixed positive really has c=7.
    for n, s, chosen, pos, required_c, grade_needed, cap, f, cover, pure in modes:
        unmarked = XM & ~s
        if n != 13 or s != root_support:
            unmarked &= ~(1 << A)
        elif f != (4 + root_mode):
            unmarked &= ~(1 << A)
        if not unmarked:
            continue
        if pos:
            p, = pos
            if p == 11 and root_mode and required_c != 7:
                continue
            if required_c > unrestricted_generic_c[p]:
                continue
            slack = h[p] + required_c - grade_needed
            if n == 12 and slack != 0:
                continue
            if n == 13 and h[p] == 3:
                pure |= 1 << p
        else:
            slack = -grade_needed
        if slack < 0 or any(adj[i] & s for i in chosen):
            continue
        marks = tuple(i for i in vertices(unmarked) if not adj[i] & ~s)
        if not marks:
            continue
        shortage = excess = 0
        for i in vertices(ALL ^ s):
            d = (adj[i] & s).bit_count()
            shortage += max(0, 2 - d)
            excess += max(0, d - 2)
        if shortage > cap or excess > slack:
            continue
        option = (s, pure, min(slack - excess, cap - shortage), n - 10, f, cover)
        for i in marks:
            opts[i].append(option)
    return opts


def compatible(i, left, j, right):
    s, p, low, k, _, _ = left
    t, q, r_low, r_k, _, _ = right
    common = (s & t & (XM | LO | p | q)).bit_count()
    return ((not s & 1 << j or common <= r_k + low)
            and (not t & 1 << i or common <= k + r_low))


def complete(opts):
    if not all(opts):
        return []
    for key, options in enumerate(opts):
        opts[key] = [opt for opt in options if key == A or
                     any(compatible(key, opt, A, root) for root in opts[A])]
        if not opts[key]:
            return []
    left = sorted(X, key=lambda i: len(opts[i]))
    chosen = {}
    mins = [min(o[4] for o in choices) for choices in opts]
    cover = max(o[5] for o in opts[A])
    root_f = min(o[4] for o in opts[A])
    solutions = []

    def search(keys, f):
        if not keys:
            if all(f - o[4] <= o[5] for o in chosen.values()):
                solutions.append(tuple(chosen[i] for i in X))
            return
        i, *rest = keys
        need = sum(mins[j] for j in rest)
        for opt in opts[i]:
            if f + opt[4] + need - root_f > cover:
                continue
            if not all(compatible(i, opt, j, o) for j, o in chosen.items()):
                continue
            chosen[i] = opt
            search(rest, f + opt[4])
            del chosen[i]

    search(left, 0)
    return solutions


def residue_template(adj, root, options):
    """Check the labelled support pattern used by the discarded-low argument."""
    x_thirteens = tuple(i for i, row in enumerate(options) if row[3] == 3)
    assert len(x_thirteens) == 2 and x_thirteens[0] == A
    a, s = x_thirteens
    assert options[a][0] == options[s][0] == root
    assert all(opts[2] == 0 for opts in options)
    assert options[a][4] == options[s][4] == 5
    assert all(options[i][3] == 2 and options[i][4] == 3
               for i in X if i not in x_thirteens)

    u = tuple(vertices(root & XM))
    p, = vertices(root & mask(GEN))
    assert len(u) == 4 and root == mask(u + LOWER + (p,))
    left_support = options[u[0]][0]
    left = tuple(i for i in u if options[i][0] == left_support)
    right = tuple(i for i in u if i not in left)
    assert len(left) == len(right) == 2
    left_a, = vertices(left_support & mask(GEN))
    right_a, = vertices(options[right[0]][0] & mask(GEN))
    assert {p, left_a, right_a} == set(GEN)
    b, = vertices(adj[left[0]] & XM)
    c, = vertices(adj[right[0]] & XM)
    assert set((a, s, b, c)) == set(X) - set(u)
    assert adj[b] == mask(left) and adj[c] == mask(right)
    assert all(adj[i] == mask((b, left_a)) for i in left)
    assert all(adj[i] == mask((c, right_a)) for i in right)

    left_support = mask((a, s, b, left_a) + right)
    right_support = mask((a, s, c, right_a) + left)
    assert all(options[i][0] == left_support for i in left + (c,))
    assert all(options[i][0] == right_support for i in right + (b,))
    assert not adj[a] & adj[s]
    assert (adj[a] | adj[s]) == mask(LOWER + (p,))
    assert adj[left_a] == mask(left + (p,))
    assert adj[right_a] == mask(right + (p,))
    assert adj[p] in (mask((a, left_a, right_a)), mask((s, left_a, right_a)))
    assert all(adj[v] in (1 << a, 1 << s) for v in LOWER)
    return int(adj[p] & (1 << a) != 0)


EXPECTED = {
    (0, 0): (133056, 222, 0, 0, (0, 0)),
    (0, 1): (47238, 114, 0, 0, (0, 0)),
    (0, 2): (8529, 18, 0, 0, (0, 0)),
    (1, 0): (51436, 1428, 12, 12, (6, 6)),
    (1, 1): (18434, 894, 0, 0, (0, 0)),
    (1, 2): (2916, 120, 0, 0, (0, 0)),
}


def main():
    scopes = [tuple(map(int, sys.argv[1:]))] if len(sys.argv) > 1 else [(0, 0), (1, 0)]
    for mode, j in scopes:
        stats = Counter()
        template_count = [0, 0]
        rows = profile_rows(j)
        for adj, root, p_h in cut_projections(mode, j):
            stats['graphs'] += 1
            opts = graph_options(adj, rows, root, mode, p_h)
            if all(opts):
                stats['local'] += 1
            solutions = complete(opts)
            if solutions:
                stats['feasible'] += 1
                stats['choices'] += len(solutions)
                assert (mode, j) == (1, 0)
                for solution in solutions:
                    template_count[residue_template(adj, root, solution)] += 1
        result = (stats['graphs'], stats['local'], stats['feasible'],
                  stats['choices'], tuple(template_count))
        assert result == EXPECTED[mode, j], (mode, j, result)
        print(f"deficit {mode}, lower isolates {j}: {result}", flush=True)

if __name__ == '__main__':
    main()
