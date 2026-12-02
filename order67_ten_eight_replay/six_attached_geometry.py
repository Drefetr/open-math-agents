"""Necessary high projections for six leaves attached to outside mates."""

from collections import Counter
from itertools import combinations, product

from Order67FourteenHighSixXSevenUsedGradeTen import canonical, triangle_free_atlas
from projection import (
    FLOOR, _compatible_masks, _family_index, bits, has_high_family, known_good, maximum_options,
    members, necessary_options, support_parameters,
)
from six_paired_census import automorphisms


W = tuple(range(8))
V = tuple(range(8, 14))
WM = bits(W)
VM = bits(V)
ALL_PAIRS = tuple(combinations(W, 2))
NARROW_COMPONENTS = {
    0: ((2, 2, 4), (2, 3, 3)),
    1: ((1, 2, 5), (1, 3, 4)),
    2: ((1, 1, 6), (1, 1, 2, -4)),
    3: (),
}


def make_graph(edges):
    adj = [0] * len(W)
    for v, w in edges:
        adj[v] |= 1 << w
        adj[w] |= 1 << v
    return tuple(adj)


def graph_edges(adj):
    return tuple((v, w) for v, w in ALL_PAIRS if adj[v] & (1 << w))


def possible_mates(adj, doubles, group=None):
    """All role labelings up to automorphisms of an outside graph."""
    degrees = tuple(row.bit_count() for row in adj)
    single_domain = tuple(v for v in W if 1 <= degrees[v] <= 5)
    double_domain = tuple(v for v in W if degrees[v] <= 2)
    if group is None:
        group = tuple(automorphisms(adj))
    singles = 6 - 2 * doubles
    for double_selection in combinations(double_domain, doubles):
        available = tuple(v for v in single_domain if v not in double_selection)
        for single_selection in combinations(available, singles):
            m = tuple(2 * (v in double_selection) + (v in single_selection) for v in W)
            if not any(tuple(m[w] for w in p) < m for p in group):
                yield m


def leaf_masks(m):
    first = W[-1] + 1
    child = []
    for n in m:
        child.append(bits(range(first, first + n)))
        first += n
    assert first == V[-1] + 1
    return tuple(child)


def outside_choices(adj):
    for size in (2, 3, 4):
        for chosen in combinations(W, size):
            ws = bits(chosen)
            if any(adj[v] & ws for v in chosen):
                continue
            omitted = tuple(members(WM ^ ws))
            cross = tuple((adj[w] & ws).bit_count() for w in omitted)
            if max(cross) <= 2:
                yield ws, chosen, omitted, cross


def mark_options(m, adj, choices):
    """Generate exact XII high domains if all feasible outside grades are nine."""
    child = leaf_masks(m)
    h = tuple(row.bit_count() + n for row, n in zip(adj, m, strict=True))
    domains = {v: [] for v in V}
    for ws, chosen, omitted, cross in choices:
        roots = tuple(v for w in chosen for v in members(child[w]))
        k = 7 - len(chosen)
        if not roots or len(roots) > 6 - k or any(h[w] < 2 for w in chosen):
            continue
        available = tuple(v for w, x in zip(omitted, cross, strict=True) if x < 2
                          for v in members(child[w]))
        single_cap = tuple(child[w] for w, x in zip(omitted, cross, strict=True) if x == 1 and m[w] == 2)
        for picked in combinations(available, k):
            vl = bits(picked)
            if any(vl & pair == pair for pair in single_cap):
                continue
            row = ws | vl, 12, 5, 0, 3
            for v in roots:
                domains[v].append(row)
    return domains


def component_cuts(doubles):
    """Generate the balanced cuts from the list of degree-two components."""
    for components in NARROW_COMPONENTS[doubles]:
        edges = []
        sides = []
        m = [0] * len(W)
        offset = 0
        for order in components:
            n = abs(order)
            if n == 1:
                m[offset] = 2
            if order > 1:
                m[offset] = m[offset + n - 1] = 1
            edges.extend((v, v + 1) for v in range(offset, offset + n - 1))
            if order < 0:
                edges.append((offset, offset + n - 1))
            sides.append((tuple(range(offset, offset + n, 2)), tuple(range(offset + 1, offset + n, 2))))
            offset += n
        assert offset == len(W)
        base = make_graph(edges)
        for chosen_blocks in product(*sides):
            chosen = tuple(w for block in chosen_blocks for w in block)
            if len(chosen) == 4 and sum(m[w] for w in chosen) == 3:
                yield base, tuple(m), bits(chosen)


def from_cuts(doubles):
    candidates = set()
    for base, m, chosen in component_cuts(doubles):
        omitted = tuple(members(WM ^ chosen))
        eligible = tuple((v, w) for v, w in combinations(omitted, 2) if not base[v] & base[w])
        for add in product((False, True), repeat=len(eligible)):
            extra = tuple(edge for edge, keep in zip(eligible, add, strict=True) if keep)
            edges = (*graph_edges(base), *extra)
            adj = make_graph(edges)
            if any(adj[v] & adj[w] for v, w in extra):
                continue
            if any(adj[v].bit_count() > 2 for v in omitted if m[v] == 2):
                continue
            candidates.add(canonical(adj, labels=m))
    return candidates


def atlas_audit(doubles):
    """Independent structural enumeration and marked-domain differential."""
    cuts = set()
    counts = Counter()
    for adj in triangle_free_atlas(len(W)):
        choices = tuple(outside_choices(adj))
        for m in possible_mates(adj, doubles):
            counts['colored bases'] += 1
            rows = mark_options(m, adj, choices)
            narrow = any((row[0] & VM).bit_count() == 3 for options in rows.values() for row in options)
            if narrow:
                counts['bases with three peers'] += 1
                cuts.add(canonical(adj, labels=m))
            if not all(rows.values()):
                continue
            counts['some XII at every leaf'] += 1
            h = tuple(adj[w].bit_count() + m[w] for w in W)
            upper = tuple(min(7, 9 - h[w]) for w in W)
            case = graph_edges(adj), m, 0, 0, upper
            _, _, public = necessary_options(case, orders=(12,))
            assert all(set(rows[v]) == set(public[v]) for v in V), case
            counts['differential checks'] += 1
            if has_high_family(rows, VM):
                counts['mark-only joint'] += 1
            wide = {v: tuple(row for row in options if (row[0] & VM).bit_count() >= 4)
                    for v, options in rows.items()}
            if has_high_family(wide, VM):
                counts['mark-only joint wide'] += 1
    return cuts, counts


def initial_good(adj, m, grade_mask, alpha):
    """Label-independent low-good certificates on one exact grade-nine pattern."""
    mates = bits(w for w in W if m[w])
    h = tuple(adj[w].bit_count() + m[w] for w in W)
    good = VM
    for w in members(grade_mask & WM):
        if h[w] <= 2 or h[w] == 3 and (
            alpha == 12 or adj[w] & mates or (WM & ~mates & ~(1 << w)).bit_count() < 3
        ):
            good |= 1 << w
    return good


def maximum_shapes(adj, m, alpha):
    """Maximum support projection, modulo permuting children of each mate."""
    child = leaf_masks(m)
    t_min = (FLOOR[alpha] - 5 * alpha + 3) // 4
    k_min = 1 if alpha == 12 else 4
    for ws in range(WM + 1):
        chosen = tuple(members(ws))
        if any(adj[w] & ws for w in chosen):
            continue
        omitted = tuple(members(WM ^ ws))
        cross = tuple((adj[w] & ws).bit_count() for w in omitted)
        for selected in product(*(range(m[w] + 1) for w in omitted)):
            k = sum(selected)
            t = len(chosen) + k
            if k < k_min or not t_min <= t <= alpha:
                continue
            high_excess = sum(max(0, x + p - 2) for x, p in zip(cross, selected, strict=True))
            offset = 5 * (alpha - t) + 9 * k - FLOOR[alpha] - high_excess
            if offset + 9 * len(chosen) < 0:
                continue
            support = ws | bits(v for w, p in zip(omitted, selected, strict=True)
                                for v in tuple(members(child[w]))[:p])
            yield support, chosen, offset


def viable_family(variants, index, compatible, max_shapes, h, low, good):
    """Check that one maximum support can coexist with six marked supports."""
    def visit(remaining):
        if not remaining:
            return True
        mark = min(remaining, key=lambda v: remaining[v].bit_count())
        for candidate in members(remaining[mark]):
            rest = {v: rows & compatible[candidate] for v, rows in remaining.items() if v != mark}
            if all(rest.values()) and visit(rest):
                return True
        return False

    grades = tuple(d + n for d, n in zip(h, low, strict=True))
    for support, chosen, offset in max_shapes:
        slack = offset + sum(grades[w] for w in chosen)
        if slack < 0:
            continue
        allowed = {v: rows if not support & (1 << v) else bits(
            i for i in members(rows) if (support & variants[i][1] & good).bit_count() <= 3 + slack
        ) for v, rows in index.items()}
        if all(allowed.values()) and visit(allowed):
            return True
    return False


def grade_patterns(adj, m, stabilizer):
    h = tuple(adj[w].bit_count() + m[w] for w in W)
    unassigned = tuple(w for w in W if not m[w] and h[w] >= 2)
    mates = bits(w for w in W if m[w])
    for flags in product((False, True), repeat=len(unassigned)):
        added = tuple(w for w, flag in zip(unassigned, flags, strict=True) if flag)
        outside_grades = mates | bits(added)
        if any(bits(order[w] for w in members(outside_grades)) < outside_grades for order in stabilizer):
            continue
        label_domains = tuple((9 - h[w],) if outside_grades & (1 << w) else
                              range(max(0, 6 - h[w]), min(7, 8 - h[w]) + 1) for w in W)
        if all(label_domains):
            yield outside_grades | VM, label_domains


def full_graph(adj, m):
    child = leaf_masks(m)
    return (*tuple(adj[w] | child[w] for w in W),
            *(1 << w for w in W for _ in range(m[w])))


def audit_maxima(adj, m, low, projected, alpha, neigh):
    """Compare the grouped maximum shape list with direct raw/cap enumeration."""
    child = leaf_masks(m)
    h = tuple(adj[w].bit_count() + m[w] for w in W)
    g = tuple(h[w] + low[w] for w in W)
    grouped = {(support, offset + sum(g[w] for w in chosen)) for support, chosen, offset in projected
               if offset + sum(g[w] for w in chosen) >= 0}
    direct = set()
    for support, allowance in maximum_options(support_parameters(neigh, (*low, *(8,) * len(V)),
                                                                 sizes=range(alpha + 1)), alpha):
        ws = support & WM
        for children in child:
            prefix = tuple(members(children))[:(support & children).bit_count()]
            ws |= bits(prefix)
        direct.add((ws, allowance))
    if grouped != direct:
        raise ValueError(f'Grouped maximum options disagreed for {m}, {low}')


def typed_census(alpha, doubles):
    counts = Counter()
    residues = []
    for adj in triangle_free_atlas(len(W)):
        group = tuple(automorphisms(adj))
        choices = tuple(outside_choices(adj))
        for m in possible_mates(adj, doubles, group):
            rows = mark_options(m, adj, choices)
            if not all(rows.values()) or not has_high_family(rows, VM):
                continue
            counts['mark joint bases'] += 1
            h = tuple(adj[w].bit_count() + m[w] for w in W)
            stabilizer = tuple(order for order in group if tuple(m[w] for w in order) == m)
            maxima = tuple(maximum_shapes(adj, m, alpha))
            if not maxima:
                continue
            counts['max structurally possible'] += 1
            edges = graph_edges(adj)
            neigh = full_graph(adj, m)
            audited = False
            for grade_mask, label_domains in grade_patterns(adj, m, stabilizer):
                counts['grade patterns'] += 1
                domains = {v: tuple(row for row in options if not row[0] & ~grade_mask)
                           for v, options in rows.items()}
                if not all(domains.values()):
                    continue
                counts['individual grade patterns'] += 1
                initial = initial_good(adj, m, grade_mask, alpha)
                variants, index = _family_index(domains)
                compatible = _compatible_masks(variants, initial)
                upper = tuple(max(r) for r in label_domains)
                if not audited:
                    audit_maxima(adj, m, upper, maxima, alpha, neigh)
                    audited = True
                    counts['differential maximum checks'] += 1
                if not viable_family(variants, index, compatible, maxima, h, upper, initial):
                    continue
                counts['joint grade patterns'] += 1
                grade_stabilizer = tuple(order for order in stabilizer if bits(order[w] for w in members(
                    grade_mask & WM)) == grade_mask & WM)
                for low in product(*label_domains):
                    if any(tuple(low[w] for w in order) < low for order in grade_stabilizer):
                        continue
                    counts['typed'] += 1
                    if not viable_family(variants, index, compatible, maxima, h, low, initial):
                        continue
                    counts['initial joint'] += 1
                    c = (*low, *(8,) * len(V))
                    parameters = tuple(support_parameters(neigh, c, sizes=range(alpha + 1)))
                    good = known_good(neigh, c, parameters, V, high=False, maximum_order=alpha)
                    if initial & ~good:
                        raise ValueError(f'Initial low-good certificates disagreed for {adj}, {m}, {low}')
                    joint = _compatible_masks(variants, good) if good != initial else compatible
                    if viable_family(variants, index, joint, maxima, h, low, good):
                        counts['exact joint'] += 1
                        residues.append((edges, m, 0, 0, low))
    return dict(counts), tuple(sorted(residues))
