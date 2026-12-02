"""High-only generators for six eight-spoke leaves with one pair and distinct mates."""

from collections import Counter, defaultdict
from itertools import combinations, permutations, product

from Order67FourteenHighSixXSevenUsedGradeTen import triangle_free_atlas
from Order67FourteenHighThirteenDegreeNineManyEight import labeled_graph
from projection import ALL, bits, has_high_family, known_good, members, necessary_options, support_parameters


OUTSIDE = range(8)
V = range(8, 14)
V_MASK = bits(V)


def seed_cases(alpha):
    yield (3, 5), (0, 1)
    yield (3, 5), (1, 0)
    if alpha == 12:
        yield (2, 6), (0, 0)
        yield (4, 4), (0, 0)
        yield (2, 2), (0, 0)


def three_peer_cases(alpha):
    for (length, second), parity in seed_cases(alpha):
        ends = (0, length - 1, length, length + second - 1)
        attached = tuple(int(v in ends) for v in range(8))
        edges = tuple((v, v + 1) for v in range(length - 1)) + tuple(
            (v, v + 1) for v in range(length, length + second - 1))
        picked = set(range(parity[0], length, 2)) | set(range(length + parity[1], length + second, 2))
        if length + second == 4:
            edges += ((4, 5), (4, 7), (5, 6), (6, 7))
            picked.update((4, 6))
        missed = tuple(v for v in range(8) if v not in picked)
        variable_labels = tuple(v for v in missed if v not in ends)
        base = [set() for _ in range(8)]
        for v, w in edges:
            base[v].add(w)
            base[w].add(v)
        admissible = tuple(pair for pair in combinations(missed, 2) if not base[pair[0]] & base[pair[1]])
        for flags in product((False, True), repeat=len(admissible)):
            added = tuple(pair for pair, selected in zip(admissible, flags, strict=True) if selected)
            adj = [row.copy() for row in base]
            for v, w in added:
                adj[v].add(w)
                adj[w].add(v)
            if any(adj[v] & adj[w] for v, w in added) or any(len(adj[v]) > 3 for v in ends):
                continue
            h = tuple(len(adj[v]) + attached[v] for v in range(8))
            ranges = tuple(range(max(0, 6 - h[v]), min(7, 9 - h[v]) + 1) for v in variable_labels)
            for labels in product(*ranges):
                c = [7] * 8
                for v in ends:
                    c[v] = 9 - h[v]
                for v, label in zip(variable_labels, labels, strict=True):
                    c[v] = label
                yield tuple(sorted(edges + added)), attached, 1, 0, tuple(c)


def has_three_peer_family(case, alpha):
    neigh, c, domains = necessary_options(case, orders=(12,))
    threes = {v: tuple(row for row in rows if (row[0] & V_MASK).bit_count() == 3)
              for v, rows in domains.items()}
    initial = tuple({**domains, v: rows} for v, rows in threes.items() if rows)
    families = tuple(rows for rows in initial if has_high_family(rows, V_MASK))
    if not families:
        return False
    para = tuple(support_parameters(neigh, c, sizes=range(alpha + 1)))
    good = known_good(neigh, c, para, domains, high=False, maximum_order=alpha)
    return any(has_high_family(rows, good) for rows in families)


def automorphisms(neighbors):
    degree = tuple(row.bit_count() for row in neighbors)
    groups = defaultdict(list)
    for v in OUTSIDE:
        fingerprint = degree[v], tuple(sorted(degree[w] for w in members(neighbors[v])))
        groups[fingerprint].append(v)
    for targets in product(*(permutations(group) for group in groups.values())):
        order = list(OUTSIDE)
        for group, image in zip(groups.values(), targets, strict=True):
            for v, w in zip(group, image, strict=True):
                order[v] = w
        if all(bits(order[w] for w in members(neighbors[v])) == neighbors[order[v]] for v in OUTSIDE):
            yield tuple(order)


def permutations_of_mask(mask, order):
    return bits(order[v] for v in members(mask))


def potential_terminals(neigh):
    rows = {}
    outside = {k: tuple(bits(a) for a in combinations(OUTSIDE, k)) for k in (2, 3)}
    for v in V:
        choices = []
        for k in (4, 5):
            for leaves in combinations((w for w in V if w != v), k):
                picked = bits(leaves)
                if any(neigh[w] & picked for w in leaves):
                    continue
                unavailable = bits(i for i in OUTSIDE if neigh[i] & picked)
                for ws in outside[7 - k]:
                    if ws & unavailable or not neigh[v] & (ws | picked):
                        continue
                    supp = ws | picked
                    if any(neigh[w] & supp for w in members(ws)):
                        continue
                    if any((neigh[w] & supp).bit_count() >= 3 for w in members(ALL ^ supp)):
                        continue
                    choices.append((supp, 12, 5, 0, 3))
        if not choices:
            return {}
        rows[v] = tuple(choices)
    return rows


def four_peer_census():
    counts = Counter()
    output = []
    for core in triangle_free_atlas(8):
        eligible = tuple(v for v in OUTSIDE if 1 <= core[v].bit_count() <= 3)
        if len(eligible) < 4:
            continue
        group = tuple(automorphisms(core))
        edges = tuple((v, w) for v, w in combinations(OUTSIDE, 2) if core[v] & (1 << w))
        for selected in combinations(eligible, 4):
            mate_mask = bits(selected)
            if any(permutations_of_mask(mate_mask, order) < mate_mask for order in group):
                continue
            counts['marked cores'] += 1
            unassigned = tuple(v for v in OUTSIDE if not mate_mask & (1 << v))
            attach = tuple(int(bool(mate_mask & (1 << v))) for v in OUTSIDE)
            neigh, *_ = labeled_graph((edges, attach, 1, 0, (0,) * len(OUTSIDE)))
            h = tuple(row.bit_count() for row in neigh)
            choices = potential_terminals(neigh)
            if not choices:
                continue
            counts['structural local'] += 1
            params = None
            stabilizer = tuple(order for order in group if permutations_of_mask(mate_mask, order) == mate_mask)
            for grade_bits in range(16):
                at_nine = tuple(v for i, v in enumerate(unassigned) if grade_bits & (1 << i))
                if any(h[v] < 2 for v in at_nine):
                    continue
                grade_mask = V_MASK | mate_mask | bits(at_nine)
                domains = {v: tuple(row for row in rows if not row[0] & ~grade_mask) for v, rows in choices.items()}
                if not all(domains.values()):
                    continue
                counts['local grade patterns'] += 1
                core_good = V_MASK | bits(v for v in members(grade_mask & ~V_MASK) if h[v] <= 3)
                if not has_high_family(domains, core_good):
                    continue
                counts['joint grade patterns'] += 1
                domains_c = tuple((9 - h[v],) if grade_mask & (1 << v) else
                                  range(max(0, 6 - h[v]), min(7, 8 - h[v]) + 1) for v in OUTSIDE)
                for c0 in product(*domains_c):
                    if any(tuple(c0[v] for v in order) < c0 for order in stabilizer):
                        continue
                    counts['typed'] += 1
                    c = (*c0, *(8,) * len(V))
                    para = tuple(support_parameters(neigh, c, sizes=range(13)))
                    good = known_good(neigh, c, para, domains, high=False, maximum_order=12)
                    if not has_high_family(domains, good):
                        continue
                    counts['joint'] += 1
                    case = edges, attach, 1, 0, c0
                    _, _, public = necessary_options(case, orders=(12,))
                    if any(set(domains[v]) != {row for row in public[v]
                                               if (row[0] & V_MASK).bit_count() >= 4} for v in V):
                        raise ValueError(f'Direct XII domains disagreed for {case}')
                    output.append(case)
    return dict(counts), output
