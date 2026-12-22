"""Necessary low incidence constraints for an exact sole-D high cut."""

import argparse
import json
from itertools import combinations
from pathlib import Path

from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Solver


ALL = (1 << 14) - 1


def bits(mask):
    return [i for i in range(14) if mask & 1 << i]


def load(path):
    data = Path(path).read_bytes()
    return json.loads(data.decode("utf-16" if data.startswith(b"\xff\xfe") else "utf-8"))


def forced_clique(rows, ordinary):
    """Return the low labels of a forced ordinary independent set, if found."""
    size = 14 + len(rows)
    forced = [0] * size
    for i in range(14):
        forced[i] = ALL ^ (ordinary[i] | 1 << i)
    for j, (_, bare, row) in enumerate(rows, 14):
        forced[j] = ALL ^ row
        for i in bits(forced[j]):
            forced[i] |= 1 << j
        for i, (_, bare_other, row_other) in enumerate(rows[:j-14], 14):
            if bare & row_other or bare_other & row:
                forced[i] |= 1 << j
                forced[j] |= 1 << i

    def clique(remaining, needed):
        if needed == 0:
            return 0
        while remaining.bit_count() >= needed:
            bit = remaining & -remaining
            remaining ^= bit
            i = bit.bit_length() - 1
            tail = clique(remaining & forced[i], needed - 1)
            if tail is not None:
                return tail | bit
        return None

    found = clique(((1 << size) - 1) ^ ALL, 9)
    if found is None:
        found = clique((1 << size) - 1, 11)
    if found is not None:
        return [lit for j, (lit, _, _) in enumerate(rows, 14) if found & 1 << j]
    return None


def feasible(case, engine, native=False, skip_row_cap=False, seed=False, low_link=False,
             coverage_seed=False, independent_low=False, forced_independent=False, all_nine=False,
             zero_coverage=False, eta_four_links=False, private_low=False,
             extra_nine=False, extra_eight=False, share_counters=False):
    b, c, adj, ordinary = (case[key] for key in ("b", "c", "adj", "ord"))
    ell = case["lowUpper"] if "lowUpper" in case else case["\u2113"]
    variable = [i for i in range(14) if ell[i] > c[i]]
    pure = [ell[i] == c[i] and adj[i] == ordinary[i] for i in range(14)]
    variable_mask = sum(1 << i for i in variable)
    assert b[0] == 10 and c[0] == 4 and b.count(10) == 1 and pure[0]
    star = adj[0]
    selected = bits(star)
    residual = bits(ALL ^ (star | 1))
    pool = IDPool()
    cnf = CNF()
    native_bounds = []
    reusable_bounds = {}

    def reuse_bound(key, guard):
        if not share_counters:
            return False, guard
        if key in reusable_bounds:
            active = reusable_bounds[key]
            if active is not None:
                cnf.append([active] if guard is None else [-guard,active])
                if guard is None:
                    reusable_bounds[key] = None
            return True, None
        active = None if guard is None else pool.id()
        reusable_bounds[key] = active
        if active is not None:
            cnf.append([-guard,active])
        return False, active

    def native_upper(literals, weights, bound, guard):
        total = sum(weights)
        if bound >= total:
            return
        if bound < 0:
            cnf.append([] if guard is None else [-guard])
            return
        if guard is not None:
            literals = [*literals, guard]
            weights = [*weights, total - bound]
            bound = total
        native_bounds.append((literals, weights, bound))

    def counted(literals, bound, sense="exact", guard=None):
        size = len(literals)
        if sense == "upper" and bound >= size or sense == "lower" and bound <= 0:
            return
        if bound < 0 or bound > size:
            cnf.append([] if guard is None else [-guard])
            return
        if share_counters:
            done, guard = reuse_bound(("cardinality", tuple(literals), bound, sense),guard)
            if done:
                return
        if native and size >= 8:
            weights = [1] * size
            if sense != "lower":
                native_upper(literals, weights, bound, guard)
            if sense != "upper":
                native_upper([-lit for lit in literals], weights, size - bound, guard)
            return
        encode = {"exact": CardEnc.equals, "upper": CardEnc.atmost, "lower": CardEnc.atleast}[sense]
        for clause in encode(lits=literals, bound=bound, encoding=EncType.seqcounter, vpool=pool).clauses:
            cnf.append(clause if guard is None else [-guard, *clause])

    def weighted_upper(entries, bound, guard=None):
        if share_counters:
            entries = [(lit,weight) for lit,weight in entries if weight]
            done, guard = reuse_bound(("weighted upper", tuple(entries), bound),guard)
            if done:
                return
        if native:
            entries = [(lit, weight) for lit, weight in entries if weight]
            native_upper([lit for lit, _ in entries], [weight for _, weight in entries], bound, guard)
            return
        occurrences = []
        for literal, weight in entries:
            if weight > bound >= 0:
                cnf.append([-literal] if guard is None else [-guard, -literal])
                continue
            for j in range(weight):
                if j == 0:
                    occurrences.append(literal)
                else:
                    clone = pool.id()
                    cnf.append([-clone, literal])
                    cnf.append([-literal, clone])
                    occurrences.append(clone)
        counted(occurrences, bound, "upper", guard)

    def high_intrinsic(support):
        return sum(13 - ordinary[i].bit_count() - ell[i] + pure[i] for i in bits(support))

    def known_over(support, crossing_graph, omit):
        return sum(max(0, (crossing_graph[i] & support).bit_count() - 2)
                   for i in bits(ALL ^ (support | 1 << omit)))

    def crossing_debit(support, mask, omit, crossing_graph=adj):
        return sum((crossing_graph[i] & support).bit_count() >= 2
                   for i in bits(mask & (ALL ^ (support | 1 << omit))))

    bare_spare = 20 + sum(b[i] for i in selected) - 63 - 8 - known_over(star, adj, 0)
    ordinary_spare = 36 - 8 - high_intrinsic(star) - known_over(star, ordinary, 0)
    if min(bare_spare, ordinary_spare) < 0:
        return False, 0, 0, 0

    terminal_data = {}
    for mark in (i for i in range(14) if (b[i], c[i]) == (9, 6)):
        assert pure[mark] and adj[mark].bit_count() == 3
        old = adj[mark]
        options = []
        for i, j in combinations(bits(ALL ^ (old | 1 << mark)), 2):
            pair = 1 << i | 1 << j
            support = old | pair
            if any(ordinary[i] & support for i in bits(support)):
                continue
            B = 25 + sum(b[i] for i in bits(support))
            spare = B - 63 - 6 - known_over(support, adj, mark)
            if spare < 0:
                continue
            outside = bits(ALL ^ (support | 1 << mark))
            sigma = sum(max(0, 2 - (adj[i] & support).bit_count()) for i in outside)
            if sigma + sum(7-c[i] for i in bits(support)) > 10:
                continue
            if high_intrinsic(support) + 6 + known_over(support, ordinary, mark) > 36:
                continue
            option = pool.id(("terminal", mark, i, j))
            options.append((pair, support, spare, option))
        if not options:
            return False, 0, 0, 0
        terminal_data[mark] = options
    cover_roles = {mark: [(pair, sum(1 << i for i in bits(ALL ^ (support | 1 << mark))
                                      if not ordinary[i] & support)) for pair, support, *_ in options]
                   for mark, options in terminal_data.items()}

    rows = []
    for row in range(1, ALL + 1):
        occupants = bits(row)
        if any(adj[i] & row for i in occupants):
            continue
        if any(ordinary[i] & ordinary[j] & row for i, j in combinations(occupants, 2) if ordinary[i] & 1 << j):
            continue
        extras = row & variable_mask
        chosen = extras
        while True:
            bare = row ^ chosen
            required = 0
            if seed:
                for mark, candidates in terminal_data.items():
                    if bare & 1 << mark:
                        for pair, *_ in candidates:
                            if row & pair == pair:
                                required |= pair | 1 << mark
                        if coverage_seed:
                            for pair, uncovered in cover_roles[mark]:
                                if not row & pair and row & uncovered:
                                    required |= (row & uncovered) | 1 << mark
            if bare.bit_count() <= 5 and (not seed or required == row) and all(not (ordinary[i] & row) for i in bits(bare)):
                bare_overshoot = max(0, (bare & star).bit_count() - 2)
                ordinary_overshoot = max(0, (row & star).bit_count() - 2)
                if bare & 1:
                    bare_overshoot += crossing_debit(star, bare, 0)
                    ordinary_overshoot += sum((ordinary[i] & star).bit_count() >= 2 for i in bits(row & (ALL ^ (star | 1))))
                if bare_overshoot <= bare_spare and ordinary_overshoot <= ordinary_spare:
                    maximum = min([c[i] for i in bits(bare)] + [ell[i] - c[i] for i in bits(chosen)])
                    copies = [pool.id(("row", bare, row, j)) for j in range(maximum)]
                    for i in range(1, len(copies)):
                        cnf.append([-copies[i], copies[i-1]])
                    rows.extend((lit, bare, row, bare_overshoot, ordinary_overshoot) for lit in copies)
            if not chosen:
                break
            chosen = (chosen - 1) & extras

    def count_ordinary_uncovered(support, n_low, retained_row, guard=None):
        if not zero_coverage or seed:
            return
        contacted_highs = sum(1 << i for i in bits(ALL ^ support) if ordinary[i] & support)
        uncontacted_highs = 14 - (support | contacted_highs).bit_count()
        covered_low = [lit for lit, _, row, *_ in rows if row & support]
        minimum = 106 + 2*uncontacted_highs - 17*n_low
        expenditures = [(lit, (row & contacted_highs).bit_count())
                        for lit, bare, row, *_ in rows if retained_row(bare, row)]
        weighted_upper([(-lit, 2) for lit in covered_low] + expenditures,
                       2*len(covered_low) - minimum, guard)

    if not skip_row_cap:
        counted([lit for lit, *_ in rows], len(terminal_data) if seed and not coverage_seed else 53, "upper")
    for i in range(14):
        counted([lit for lit, bare, *_ in rows if bare & 1 << i], c[i], "upper" if seed else "exact")
    if independent_low and not seed:
        for support in range(1, ALL + 1):
            chosen = bits(support)
            t = len(chosen)
            if t < 4 or any(ordinary[i] & support for i in chosen):
                continue
            if t > 10:
                return False, len(rows), pool.top, len(cnf.clauses)
            retain = 10 - t
            B = 5*retain + sum(b[i] for i in chosen)
            deficit = sum(7 - c[i] for i in chosen)
            intrinsic = high_intrinsic(support)
            for mark in bits(ALL ^ support):
                if c[mark] < retain:
                    continue
                E = max(0, retain + (adj[mark] & support).bit_count() - 2) + known_over(support, adj, mark)
                O = max(0, retain + (ordinary[mark] & support).bit_count() - 2) + known_over(support, ordinary, mark)
                sigma = sum(max(0, 2 - (adj[i] & support).bit_count()) for i in bits(ALL ^ (support | 1 << mark)))
                impossible = B - E < 63 or intrinsic + O > 36 or deficit + sigma > 15 - retain
                counted([lit for lit, bare, row, *_ in rows if bare & 1 << mark and row & support],
                        c[mark] - retain + int(impossible), "lower")
    nonbare = [[] for _ in range(14)]
    for i in variable:
        nonbare[i] = [lit for lit, bare, row, *_ in rows if (row ^ bare) & 1 << i]
        maximum = ell[i] - c[i]
        high_extra = (ordinary[i] ^ adj[i]).bit_count()
        counted(nonbare[i], maximum, "upper")
        if seed:
            continue
        if not high_extra:
            # A unique extra has no triangle witness.
            for lit in nonbare[i]:
                cnf.append([-lit, *[other for other in nonbare[i] if other != lit]])
        elif high_extra == 1:
            counted(nonbare[i], 1, "lower")

    gains = [(lit, (row & star & ~bare).bit_count()) for lit, bare, row, *_ in rows]
    possible_gain = sum(weight for _, weight in gains)
    crossing_cap = sum(min(2, (ordinary[i] & star).bit_count()) for i in residual)
    intrinsic = sum(13 - ordinary[i].bit_count() - c[i] + pure[i] for i in selected)
    known = known_over(star, ordinary, 0)
    # Every pure anchor lacks one private place. Other known shortages are
    # additive if no ordinary HH pair can occupy a low-good private slot.
    for i in selected:
        if pure[i] or ell[i] > c[i]:
            continue
        candidates = [j for j in residual if not (adj[j] & star) and ordinary[j] & star == 1 << i]
        intrinsic += not any(ordinary[j] & 1 << k for j, k in combinations(candidates, 2))
    if not seed:
        weighted_upper([(-lit, weight) for lit, weight in gains],
                       possible_gain - 44 + crossing_cap + sum(c[i] - pure[i] for i in selected))
        missing_slots = []
        if private_low:
            for i in selected:
                if ell[i] == c[i]:
                    continue
                missing = pool.id(("missing ordinary private place", i))
                missing_slots.append((missing,1))
                available_highs = [j for j in residual if not adj[j] & star and ordinary[j] & star == 1 << i]
                available_lows = [lit for lit, bare, row, *_ in rows if row & star == 1 << i and not bare & 1 << i]
                counted(available_lows,2-len(available_highs),"lower",-missing)
        weighted_upper([(-lit, weight) for lit, weight in gains] + [(lit, eo) for lit, _, _, _, eo in rows] + missing_slots,
                       possible_gain + 36 - intrinsic - 8 - known)
    weighted_upper([(lit, eb) for lit, _, _, eb, _ in rows], bare_spare)
    weighted_upper([(lit, eo) for lit, _, _, _, eo in rows], ordinary_spare)
    count_ordinary_uncovered(star, 4, lambda bare, row: bare & 1)

    for i, j in ([] if seed else combinations(range(14), 2)):
        if ordinary[i] & 1 << j and not (adj[i] & 1 << j or ordinary[i] & ordinary[j]):
            pair = 1 << i | 1 << j
            cnf.append([lit for lit, _, row, *_ in rows if row & pair == pair])

    for mark, options in terminal_data.items():
        for pair, support, spare, option in options:
            drop = [lit for lit, bare, row, *_ in rows if bare & 1 << mark and row & pair == pair]
            counted(drop, 1, guard=option)
            for lit, bare, row, *_ in rows:
                if bare & 1 << mark and row & pair and row & pair != pair:
                    cnf.append([-option, -lit])
            if not seed or coverage_seed:
                for high in bits(ALL ^ (support | 1 << mark)):
                    if ordinary[high] & support:
                        continue
                    counted([lit for lit, bare, row, *_ in rows
                             if bare & 1 << mark and row & 1 << high and not (row & pair)],
                            1, "lower", option)
            contributions = []
            for lit, bare, row, *_ in rows:
                cost = max(0, (bare & support).bit_count() - 2)
                if bare & 1 << mark and not row & pair:
                    cost += crossing_debit(support, bare, mark)
                if cost:
                    contributions.append((lit, cost))
            weighted_upper(contributions, spare, guard=option)
            count_ordinary_uncovered(support, 5, lambda bare, row: bare & 1 << mark and not row & pair, option)
        counted([option for _, _, _, option in options], 1)

    if all_nine and not seed:
        for mark in (i for i, grade in enumerate(b) if grade == 9 and i not in terminal_data):
            old = adj[mark]
            options = []
            available = bits(ALL ^ (old | 1 << mark))

            def add_option(n, support, added, dropped_low, dropped_high):
                if any(ordinary[i] & support for i in bits(support)):
                    return
                r = c[mark] - dropped_low
                new_low = n - support.bit_count() - r
                floor = 52 if n == 9 else 63
                B = 5 * (n - support.bit_count()) + sum(b[i] for i in bits(support))
                E = max(0, r + (old & support).bit_count() - 2)
                O = max(0, r + (ordinary[mark] & support).bit_count() - 2)
                bare_spare = B - floor - E - known_over(support, adj, mark)
                ordinary_spare = (19 if n == 9 else 36) - O - high_intrinsic(support) - known_over(support, ordinary, mark)
                if min(bare_spare, ordinary_spare) < 0:
                    return
                outside = bits(ALL ^ (support | 1 << mark))
                deficit = sum(7-c[i] for i in bits(support))
                shortage = sum(max(0, 2 - (adj[i] & support).bit_count()) for i in outside)
                if deficit + shortage > 5*n + 28 - r - floor:
                    return
                guard = pool.id(("general nine option", mark, n, support, added, dropped_low, dropped_high))
                options.append(guard)
                can_identify_retained = not dropped_low or bool(added)
                selected_low_rows = []
                discarded_low_rows = []
                new_low_rows = []
                bare_weights = []
                ordinary_weights = []
                for lit, bare, row, *_ in rows:
                    eb = max(0, (bare & support).bit_count() - 2)
                    eo = max(0, (row & support).bit_count() - 2)
                    if bare & 1 << mark:
                        hits = row & added
                        if hits:
                            if not dropped_low or hits != added:
                                cnf.append([-guard, -lit])
                            else:
                                discarded_low_rows.append(lit)
                        elif can_identify_retained:
                            selected_low_rows.append((lit, row))
                            eb += crossing_debit(support, bare, mark)
                            eo += crossing_debit(support, row, mark, ordinary)
                    elif dropped_high is not None and row & 1 << dropped_high and not row & support:
                        new_low_rows.append(lit)
                    bare_weights.append((lit, eb))
                    ordinary_weights.append((lit, eo))
                if dropped_low and added:
                    counted(discarded_low_rows, 1, guard=guard)
                if dropped_high is not None:
                    counted(new_low_rows, new_low, "lower", guard)
                if can_identify_retained and new_low == 0:
                    for i in outside:
                        if not ordinary[i] & support:
                            counted([lit for lit, row in selected_low_rows if row & 1 << i], 1, "lower", guard)
                weighted_upper(bare_weights, bare_spare, guard)
                weighted_upper(ordinary_weights, ordinary_spare, guard)
                count_ordinary_uncovered(support, n - support.bit_count(), lambda bare, row:
                                         can_identify_retained and bare & 1 << mark and not row & added, guard)

            def grow(kept, maximum, dropped_low, dropped_high):
                eligible = available if dropped_high is None else [i for i in available if ordinary[i] & 1 << dropped_high]
                for count in range(maximum + 1):
                    for chosen in combinations(eligible, count):
                        entered = sum(1 << i for i in chosen)
                        add_option(10, kept | entered, entered, dropped_low, dropped_high)

            add_option(9, old, 0, False, None)
            grow(old, 1, False, None)
            if c[mark]:
                grow(old, 2, True, None)
            for removed in bits(old):
                grow(old ^ 1 << removed, 2, False, removed)
            counted(options, 1)

    if (eta_four_links or extra_nine) and not seed:
        f_marks, u_marks = [], []
        if eta_four_links:
            assert ordinary == adj
            assert sum(6 - c[i] for i in selected) == 4
            f_marks = [i for i in selected if (b[i], c[i], ell[i]) == (7, 3, 8)]
            u_marks = [i for i in selected if (b[i], c[i], ell[i]) == (8, 5, 7)]
            assert set(variable) == set(f_marks + u_marks)
            assert (len(f_marks),len(u_marks)) in [(1,0),(0,2)]
            if f_marks:
                assert sorted(b[i] for i in selected if i not in f_marks) == [9]*5
                assert 8 + known + intrinsic - 36 >= 4
                counted(nonbare[f_marks[0]],4,"lower")
            else:
                assert all(pure[i] and b[i] == 9 for i in selected if i not in u_marks)
                # Four other pure grade-nine anchors and the center cost 28.
                # A pure U and the other U would add at least 6+3.
                for mark in u_marks:
                    counted(nonbare[mark], 2)
                    extras = [(lit,bare) for lit,bare,row,*_ in rows if (row ^ bare) & 1 << mark]
                    for (lit,bare),(other,bare_other) in combinations(extras, 2):
                        if bare & bare_other:
                            cnf.append([-lit, -other])
        else:
            for mark in variable:
                if b[mark] not in [7,8]:
                    continue
                original = adj[mark]
                initial_B = 5*(9-original.bit_count()) + sum(b[i] for i in bits(original))
                known_ordinary = high_intrinsic(original) + known_over(original,ordinary,mark)
                if initial_B-b[mark]+2 >= 52 and known_ordinary+7 <= 19:
                    continue
                if b[mark] == 8:
                    u_marks.append(mark)
                elif mark in selected:
                    lower = 8+known+intrinsic-36-sum(ell[i]-c[i] for i in selected if i != mark)
                    if lower >= 3:
                        f_marks.append(mark)
                        counted(nonbare[mark], lower, "lower")

        for mark in f_marks + u_marks:
            original = adj[mark]
            initial_B = 5*(9-original.bit_count()) + sum(b[i] for i in bits(original))
            assert initial_B - b[mark] + 2 < 52 or high_intrinsic(original) + known_over(original,ordinary,mark) + 7 > 19
            old_extras = 9-b[mark]
            available = bits(ALL ^ (original | 1 << mark))
            modes = []

            def add_extra_nine_successor(kept, added, drop_bare, drop_extra, drop_high):
                support = kept | added
                if any(ordinary[i] & support for i in bits(support)):
                    return
                retained_bare = c[mark] - drop_bare
                retained_extra = old_extras - drop_extra
                r = 10-support.bit_count()
                new_low = r-retained_bare-retained_extra
                B = 5*r + sum(b[i] for i in bits(support))
                E = max(0, retained_bare + (original & support).bit_count() - 2)
                O = E + retained_extra
                bare_slack = B - E - known_over(support, adj, mark) - 63
                ordinary_slack = 36 - O - known_over(support, ordinary, mark) - high_intrinsic(support)
                if min(bare_slack, ordinary_slack) < 0:
                    return
                outside = bits(ALL ^ (support | 1 << mark))
                deficit = sum(7-c[i] for i in bits(support))
                shortage = sum(max(0,2-(adj[i] & support).bit_count()) for i in outside)
                if deficit + shortage > 15-retained_bare:
                    return
                opt = pool.id(("eta-four extra nine", mark, kept, added, drop_bare, drop_extra, drop_high))
                modes.append((opt, support, added, drop_extra))
                removed_c = []
                held_c = []
                held_extra = []
                removed_extra = []
                new_low_rows = []
                bare_weights = []
                ordinary_weights = []
                identifiable = not drop_bare or bool(added)
                for lit, bare, row, *_ in rows:
                    e_b = max(0,(bare & support).bit_count()-2)
                    e_o = max(0,(row & support).bit_count()-2)
                    if bare & 1 << mark:
                        hits = row & added
                        if hits:
                            if not drop_bare or hits != added:
                                cnf.append([-opt,-lit])
                            else:
                                removed_c.append(lit)
                        elif identifiable:
                            held_c.append((lit,row))
                            e_b += crossing_debit(support,bare,mark)
                            e_o += crossing_debit(support,row,mark,ordinary)
                    elif row & 1 << mark:
                        if not row & support:
                            held_extra.append(lit)
                        if added and row & added == added:
                            removed_extra.append(lit)
                    if drop_high is not None and not bare & 1 << mark and row & 1 << drop_high and not row & support:
                        new_low_rows.append(lit)
                    bare_weights.append((lit,e_b))
                    ordinary_weights.append((lit,e_o))
                if drop_bare and added:
                    counted(removed_c,1,guard=opt)
                if old_extras == 2:
                    counted(held_extra,retained_extra,"lower",opt)
                    if drop_extra and added:
                        counted(removed_extra,1,"lower",opt)
                if drop_high is not None:
                    counted(new_low_rows,new_low,"lower",opt)
                if r == retained_bare and identifiable:
                    for i in outside:
                        if not ordinary[i] & support:
                            counted([lit for lit,row in held_c if row & 1 << i],1,"lower",opt)
                weighted_upper(bare_weights,bare_slack,opt)
                weighted_upper(ordinary_weights,ordinary_slack,opt)
                count_ordinary_uncovered(support,r,lambda bare,row: identifiable and bare & 1 << mark and not row & added,opt)

            def extra_nine_extensions(kept, max_new, drop_bare=False, drop_extra=False, drop_high=None):
                candidates = available if drop_high is None else [i for i in available if ordinary[i] & 1 << drop_high]
                for count in range(max_new+1):
                    for group in combinations(candidates,count):
                        extra_high = sum(1 << i for i in group)
                        add_extra_nine_successor(kept,extra_high,drop_bare,drop_extra,drop_high)

            extra_nine_extensions(original,1)
            extra_nine_extensions(original,2,drop_bare=True)
            extra_nine_extensions(original,2,drop_extra=True)
            for i in bits(original):
                extra_nine_extensions(original ^ 1 << i,2,drop_high=i)
            if old_extras == 2:
                counted([opt for opt,*_ in modes],1)
            else:
                for lit,bare,row,*_ in rows:
                    if (row ^ bare) & 1 << mark:
                        applicable = [opt for opt,support,added,drop_extra in modes
                                      if (row & added == added if drop_extra else not row & support)]
                        cnf.append([-lit,*applicable])

    if extra_eight and not seed:
        for mark in selected:
            lower = 8+known+intrinsic-36-sum(ell[i]-c[i] for i in selected if i != mark)
            if b[mark] != 6 or lower < 3 or ell[mark] <= c[mark]:
                continue
            counted(nonbare[mark], lower, "lower")
            original = adj[mark]
            bare_rows = [(lit,row) for lit,bare,row,*_ in rows if bare & 1 << mark]
            extra_rows = [(lit,row) for lit,bare,row,*_ in rows if (row ^ bare) & 1 << mark]
            all_bare_labels = frozenset(lit for lit,_ in bare_rows)

            def advance(states, n):
                enlarged = set()
                for support, retained_bare, retained_extra, dropped_bare, dropped_extra in states:
                    losses = [(None,0)]
                    losses.extend(("high",i) for i in bits(support))
                    if retained_bare:
                        losses.append(("bare low",0))
                    if retained_extra:
                        losses.append(("extra low",0))
                    if n-support.bit_count()-retained_bare-retained_extra:
                        losses.append(("new low",0))
                    for kind, vertex in losses:
                        kept = support ^ 1 << vertex if kind == "high" else support
                        options = [i for i in bits(ALL ^ (support | 1 << mark)) if not ordinary[i] & kept]
                        if kind == "high":
                            options = [i for i in options if ordinary[i] & 1 << vertex]
                        for count in range(2 + int(kind is not None)):
                            for entering in combinations(options,count):
                                additions = sum(1 << i for i in entering)
                                if any(ordinary[i] & additions for i in entering):
                                    continue
                                certificate = (additions,support)
                                enlarged.add((kept | additions, retained_bare - int(kind == "bare low"),
                                              retained_extra - int(kind == "extra low"),
                                              tuple(sorted(dropped_bare + ((certificate,) if kind == "bare low" else ()))),
                                              tuple(sorted(dropped_extra + ((certificate,) if kind == "extra low" else ())))))
                return enlarged

            def low_requirements(available, support, kept, lost):
                slots = []
                if kept:
                    slots.append((frozenset(lit for lit,row in available if not row & support),kept))
                for need, avoid in lost:
                    slots.append((frozenset(lit for lit,row in available if row & need == need and not row & avoid),1))
                for count in range(1,len(slots)+1):
                    for group in combinations(slots,count):
                        yield frozenset().union(*(lits for lits,_ in group)),sum(n for _,n in group)

            nines = advance([(original,c[mark],2,(),())],8)
            tens = advance(nines,9)
            opts = []
            for n, states in ((9,nines),(10,tens)):
                floor = 52 if n == 9 else 63
                for state in sorted(states):
                    support, retained_bare, retained_extra, dropped_bare, dropped_extra = state
                    r = n-support.bit_count()
                    B = 5*r + sum(b[i] for i in bits(support))
                    E = max(0,retained_bare+(adj[mark] & support).bit_count()-2)
                    O = max(0,retained_bare+(ordinary[mark] & support).bit_count()+retained_extra-2)
                    bare_margin = B-E-known_over(support,adj,mark)-floor
                    ordinary_margin = (19 if n == 9 else 36)-O-known_over(support,ordinary,mark)-high_intrinsic(support)
                    if min(bare_margin,ordinary_margin) < 0:
                        continue
                    outside = bits(ALL ^ (support | 1 << mark))
                    deficit = sum(7-c[i] for i in bits(support))
                    shortage = sum(max(0,2-(adj[i] & support).bit_count()) for i in outside)
                    if deficit+shortage > 5*n+28-retained_bare-floor:
                        continue
                    bare_requirements = list(low_requirements(bare_rows,support,retained_bare,dropped_bare))
                    extra_requirements = list(low_requirements(extra_rows,support,retained_extra,dropped_extra))
                    requirements = bare_requirements + extra_requirements
                    if any(len(lits) < n for lits,n in requirements):
                        continue
                    option = pool.id(("two-step marked low option",mark,n,state))
                    opts.append(option)
                    for lits,least in bare_requirements:
                        if share_counters and c[mark]-least < least:
                            counted(sorted(all_bare_labels-lits),c[mark]-least,"upper",option)
                        else:
                            counted(sorted(lits),least,"lower",option)
                    for lits,least in extra_requirements:
                        counted(sorted(lits),least,"lower",option)
                    known_c = retained_bare == c[mark]
                    weights_bare, weights_ordinary = [], []
                    for lit,bare,row,*_ in rows:
                        E_b = max(0,(bare & support).bit_count()-2)
                        O_o = max(0,(row & support).bit_count()-2)
                        if known_c and bare & 1 << mark:
                            E_b += crossing_debit(support,bare,mark)
                            O_o += crossing_debit(support,row,mark,ordinary)
                        weights_bare.append((lit,E_b))
                        weights_ordinary.append((lit,O_o))
                    weighted_upper(weights_bare,bare_margin,option)
                    weighted_upper(weights_ordinary,ordinary_margin,option)
                    count_ordinary_uncovered(support,r,lambda bare,row: known_c and bare & 1 << mark,option)
            counted(opts,1)

    if low_link and not seed and len(variable) == 1 and ordinary == adj and variable[0] in selected:
        mark = variable[0]
        extras = nonbare[mark]
        initial = 8 + known + intrinsic - 36
        if initial > 0:
            tight = pool.id("ordinary fill uses all available slots")
            counted(extras, initial + 1, "lower", -tight)
            counted([lit for lit, bare, row, *_ in rows if row & star == 1 << mark and not bare & 1 << mark],
                    2, "lower", tight)
        if (b[mark], c[mark], ell[mark]) == (8, 5, 7) and all((b[i], c[i]) == (9, 6) for i in selected if i != mark):
            assert initial == 2 and all(pure[i] for i in range(14) if i != mark)
            ordinary_extras = [(lit, bare) for lit, bare, row, *_ in rows if (row ^ bare) & 1 << mark]
            for (lit, bare), (other, bare_other) in combinations(ordinary_extras, 2):
                if bare & bare_other:
                    cnf.append([-lit, -other])
            old = adj[mark]
            assert old & 1 and old.bit_count() == 3
            modes = []
            for i, j in combinations(bits(ALL ^ (old | 1 << mark)), 2):
                pair = 1 << i | 1 << j
                support = old | pair
                if any(ordinary[i] & support for i in bits(support)):
                    continue
                B = 25 + sum(b[i] for i in bits(support))
                known_bare = known_over(support, adj, mark)
                sigma = sum(max(0, 2 - (adj[i] & support).bit_count()) for i in bits(ALL ^ (support | 1 << mark)))
                deficit = sum(7 - c[i] for i in bits(support))
                for lose_old in (True, False):
                    spare = B - 63 - (5 if lose_old else 6) - known_bare
                    if spare < 0 or sigma + deficit > (11 if lose_old else 10):
                        continue
                    option = pool.id(("U successor", i, j, lose_old))
                    modes.append((option, pair, lose_old))
                    if lose_old:
                        counted([lit for lit, bare, row, *_ in rows if bare & 1 << mark and row & pair == pair], 1, guard=option)
                    for lit, bare, row, *_ in rows:
                        if bare & 1 << mark and row & pair and (not lose_old or row & pair != pair):
                            cnf.append([-option, -lit])
                    retained = [(lit, bare, row) for lit, bare, row, *_ in rows if bare & 1 << mark and not row & pair]
                    for high in bits(ALL ^ (support | 1 << mark)):
                        if ordinary[high] & support:
                            continue
                        # If an unnamed extra low stays, it may itself cover the high.
                        if not lose_old:
                            counted([lit for lit, _, row in retained if row & 1 << high], 1, "lower", option)
                    weights = []
                    for lit, bare, row, *_ in rows:
                        weight = max(0, (bare & support).bit_count()-2)
                        if bare & 1 << mark and not row & pair:
                            weight += crossing_debit(support, bare, mark)
                        weights.append((lit, weight))
                    weighted_upper(weights, spare, guard=option)
            for lit, bare, row, *_ in rows:
                if not (row ^ bare) & 1 << mark:
                    continue
                options = [option for option, pair, lose_old in modes
                           if (not row & pair if lose_old else row & pair == pair)]
                cnf.append([-lit, *options])
        if (b[mark], c[mark]) == (7, 5) and initial >= 3:
            old = adj[mark]
            assert old & 1 and old.bit_count() == 2
            options = []
            for i, j in combinations(bits(ALL ^ (old | 1 << mark)), 2):
                pair = 1 << i | 1 << j
                support = old | pair
                B = 30 + sum(b[i] for i in bits(support))
                if B != 67 or any(ordinary[i] & support for i in bits(support)):
                    continue
                if known_over(support, adj, mark):
                    continue
                sigma = sum(max(0, 2 - (adj[i] & support).bit_count()) for i in bits(ALL ^ (support | 1 << mark)))
                if sigma + sum(7 - c[i] for i in bits(support)) > 11:
                    continue
                option = pool.id(("F successor", i, j))
                options.append(option)
                counted([lit for lit, bare, row, *_ in rows if bare & 1 << mark and row & pair == pair], 1, guard=option)
                counted([lit for lit, bare, row, *_ in rows if (row ^ bare) & 1 << mark and not row & pair],
                        2, "lower", option)
                for lit, bare, row, *_ in rows:
                    if (bare & support).bit_count() > 2:
                        cnf.append([-option, -lit])
                    if not bare & 1 << mark:
                        continue
                    if (row & pair and row & pair != pair) or (not row & pair and crossing_debit(support, bare, mark)):
                        cnf.append([-option, -lit])
            counted(options, 1)
        if (b[mark], c[mark]) == (6, 5) and initial >= 3:
            assert adj[mark] == 1 and all(pure[i] for i in range(14) if i != mark)
            options = []
            selected_star = bits(star)
            cases = [(9, 3, True, 2), (10, 4, True, 1), (10, 5, True, 2), (10, 4, False, 2)]
            for n, t, p_kept, min_hit in cases:
                for anchors in combinations([i for i in range(1, 14) if i != mark], t - p_kept):
                    entering = sum(1 << i for i in anchors)
                    support = entering | int(p_kept)
                    if any(ordinary[i] & support for i in bits(support)):
                        continue
                    if not p_kept and sum(bool(support & 1 << i) for i in selected_star) < 2:
                        continue
                    floor = 52 if n == 9 else 63
                    budget = 19 if n == 9 else 36
                    removed = 7 - (n-t)
                    ordinary_center = 6 - removed - int(not p_kept)
                    if high_intrinsic(support) + ordinary_center + known_over(support, ordinary, mark) > budget:
                        continue
                    B = 5*(n-t) + sum(b[i] for i in bits(support))
                    outside = bits(ALL ^ (support | 1 << mark))
                    deficit = sum(7 - c[i] for i in bits(support))
                    sigma = sum(max(0, 2 - (adj[i] & support).bit_count()) for i in outside)
                    for dropped_extra in range(removed + 1):
                        dropped_c = removed - dropped_extra
                        r = 5 - dropped_c
                        bare_center = r + int(p_kept) - 2
                        spare = B - floor - bare_center - known_over(support, adj, mark)
                        if spare < 0 or deficit + sigma > 5*n + 28 - r - floor:
                            continue
                        option = pool.id(("degree-six successor", n, support, dropped_extra))
                        options.append(option)
                        removed_rows = []
                        kept_extra = []
                        removed_extra = []
                        weights = []
                        for lit, bare, row, *_ in rows:
                            hits = (row & entering).bit_count()
                            weight = max(0, (bare & support).bit_count()-2)
                            if bare & 1 << mark:
                                if 0 < hits < min_hit:
                                    cnf.append([-option, -lit])
                                elif hits:
                                    removed_rows.append(lit)
                                else:
                                    weight += crossing_debit(support, bare, mark)
                            elif row & 1 << mark:
                                if not hits:
                                    kept_extra.append(lit)
                                elif hits >= min_hit:
                                    removed_extra.append(lit)
                            weights.append((lit, weight))
                        counted(removed_rows, dropped_c, guard=option)
                        counted(kept_extra, 2 - dropped_extra, "lower", option)
                        counted(removed_extra, dropped_extra, "lower", option)
                        weighted_upper(weights, spare, guard=option)
            counted(options, 1)

    # Some solver adapters inspect the first literal of every clause during startup.
    # An empty clause already proves infeasibility.
    if any(not clause for clause in cnf.clauses):
        return False, len(rows), pool.top, len(cnf.clauses) + len(native_bounds)
    with Solver(name=engine, bootstrap_with=cnf.clauses) as solver:
        if native:
            solver.activate_atmost()
        for literals, weights, bound in native_bounds:
            solver.add_atmost(literals, bound, weights=weights)
        conflicts = 0
        while solver.solve():
            if not forced_independent or seed:
                return True, len(rows), pool.top, len(cnf.clauses) + len(native_bounds) + conflicts
            model = set(solver.get_model())
            violators = forced_clique([(lit, bare, row) for lit, bare, row, *_ in rows if lit in model], ordinary)
            if violators is None:
                return True, len(rows), pool.top, len(cnf.clauses) + len(native_bounds) + conflicts
            solver.add_clause([-lit for lit in violators])
            conflicts += 1
        return False, len(rows), pool.top, len(cnf.clauses) + len(native_bounds) + conflicts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file")
    parser.add_argument("--solver", default="cadical195")
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--limit", type=int)
    parser.add_argument("--dump")
    parser.add_argument("--native", action="store_true")
    parser.add_argument("--skip-row-cap", action="store_true")
    parser.add_argument("--seed", action="store_true")
    parser.add_argument("--low-link", action="store_true")
    parser.add_argument("--coverage-seed", action="store_true")
    parser.add_argument("--independent-low", action="store_true")
    parser.add_argument("--forced-independent", action="store_true")
    parser.add_argument("--all-nine", action="store_true")
    parser.add_argument("--zero-coverage", action="store_true")
    parser.add_argument("--eta-four-links", action="store_true")
    parser.add_argument("--private-low", action="store_true")
    parser.add_argument("--extra-nine", action="store_true")
    parser.add_argument("--extra-eight", action="store_true")
    parser.add_argument("--share-counters", action="store_true")
    args = parser.parse_args()
    data = load(args.file)
    assert len(data["details"]) == data["stats"]["survivors"]
    cases = data["details"][args.start:args.start + args.limit if args.limit is not None else None]
    survivors = []
    for i, case in enumerate(cases, args.start):
        result = feasible(case, args.solver, args.native, args.skip_row_cap, args.seed or args.coverage_seed,
                          args.low_link, args.coverage_seed, args.independent_low, args.forced_independent,
                          args.all_nine, args.zero_coverage, args.eta_four_links,
                          args.private_low, args.extra_nine, args.extra_eight, args.share_counters)
        print(i, *result, flush=True)
        if result[0]:
            survivors.append({**case, "sourceIndex": i})
    print("Feasible sole-D incidence tables", len(survivors), "of", len(cases), flush=True)
    if args.dump:
        Path(args.dump).write_text(json.dumps({"stats": {"survivors": len(survivors)}, "details": survivors}), encoding="utf-8")


if __name__ == "__main__":
    main()
