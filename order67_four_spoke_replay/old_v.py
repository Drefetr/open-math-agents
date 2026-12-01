"""Necessary high-only supports for the old V probe."""

from argparse import ArgumentParser
from itertools import combinations_with_replacement, product
from pathlib import Path
import json
import struct

FLOOR = {9: 52, 10: 63, 11: 74, 12: 84, 13: 95}
FULL = (1 << 14) - 1


def vertices(mask):
    while mask:
        low_bit = mask & -mask
        yield low_bit.bit_length() - 1
        mask ^= low_bit


def supports(adjacency):
    def independent_masks(available, selected):
        if not available:
            yield selected
            return
        bit = available & -available
        remaining = available ^ bit
        yield from independent_masks(remaining, selected)
        yield from independent_masks(remaining & ~adjacency[bit.bit_length() - 1], selected | bit)

    for mask in independent_masks(FULL, 0):
        selected = tuple(vertices(mask))
        outside = tuple(vertices(FULL ^ mask))
        contacts = tuple((a & mask).bit_count() for a in adjacency)
        excess = sum(max(0, contacts[v] - 2) for v in outside)
        shortage = sum(max(0, 2 - contacts[v]) for v in outside)
        yield mask, selected, contacts, excess, shortage


def options(v, lows, high, rows, pure_vertices):
    grade = [c + h for c, h in zip(lows, high)]
    d = grade[v]
    for mask, selected, contacts, excess, shortage in rows:
        if mask & (1 << v):
            continue
        t = len(selected)
        seen = contacts[v]
        lost = high[v] - seen
        raw_high = sum(grade[w] for w in selected)
        delta = sum(8 - lows[w] for w in selected)
        purity = 5 * sum(w in pure_vertices for w in selected)
        outside_excess = excess - max(0, seen - 2)
        outside_shortage = shortage - max(0, 2 - seen)
        for n in range(max(9, d + lost, t), 14):
            moves = n - d
            if t > high[v] + 2 * moves - lost:
                continue
            r = max(0, lows[v] - moves + lost)
            if t + r > n:
                continue
            effective = raw_high + 5 * (n - t) - outside_excess - max(0, seen + r - 2)
            raw_slack = effective - FLOOR[n]
            cap = 5 * n + 28 + t - r - delta - FLOOR[n]
            if (raw_slack < 0 or cap < outside_shortage
                    or purity + outside_excess + max(0, seen + r - 2) > 17 * n - 134):
                continue
            yield (n, mask, t, r, max(0, r - min(cap, raw_slack + outside_shortage)))


def inspect(adjacency, fixed, probe_number, probe_type, optimistic=True):
    high = [a.bit_count() for a in adjacency]
    mutable = [v for v in range(14) if v not in fixed]
    domains = [[fixed[v]] if v in fixed else
        [c for c in range(8, -1, -1) if 6 <= c + high[v] <= 11 and 2 * c + high[v] <= 17
         and (c + high[v] != 11 or c >= 4)]
        for v in range(14)
    ]
    if not all(domains):
        return 0, []
    rows = tuple(supports(adjacency))
    pure = {v for v, c in fixed.items() if c == 8 and high[v] == 1}

    def allowed(v, labels, allowed_pure):
        if v not in probe_type:
            yield from options(v, labels, high, rows, allowed_pure)
        else:
            for row in options(v, labels, high, rows, allowed_pure):
                if row[:2] in probe_type[v]:
                    yield row

    while optimistic:
        weakened = False
        upper = [choices[0] for choices in domains]
        for v in [*probe_number, *range(14)]:
            saved = upper[v]
            keep = []
            for c in domains[v]:
                upper[v] = c
                if c + high[v] < 7 or next(allowed(v, upper, pure), None) is not None:
                    keep.append(c)
            if not keep:
                return 0, []
            upper[v] = saved
            if len(keep) < len(domains[v]):
                domains[v] = keep
                weakened = True
        if not weakened:
            break

    tested = 0
    surviving = []
    for labels in product(*(domains[v] for v in mutable)):
        lows = [0] * 14
        for v, c in fixed.items():
            lows[v] = c
        for v, c in zip(mutable, labels):
            lows[v] = c
        tested += 1
        known_pure = {v for v, c in enumerate(lows) if c == 8 and high[v] == 1}
        for v in [*probe_number, *(u for u in range(14) if u not in probe_number)]:
            if lows[v] + high[v] < 7:
                continue
            if next(allowed(v, lows, known_pure), None) is None:
                break
        else:
            surviving.append({"adjacency": adjacency, "c": lows})
    return tested, surviving


def old_v_thirteen():
    adj = [0] * 14

    def edge(u, v):
        adj[u] |= 1 << v
        adj[v] |= 1 << u

    for v in range(1, 8):
        edge(0, v)
    for v in range(4, 7):
        edge(v, 8)
        edge(v, v + 5)
    edge(7, 12)
    edge(7, 13)
    fixed = {0: 4, 1: 8, 2: 8, 3: 8, 8: 7, **{v: 8 for v in range(9, 14)}}
    return inspect(adj, fixed, [8, 9, 12], {1: {(13, 12 | (63 << 8))}}, optimistic=False)


def old_v_twelve_keep():
    count_graphs = count_tested = 0
    surviving = []
    for delta_types in [(), (7,), (7, 7), (6,)]:
        delta = sum(8 - c for c in delta_types)
        for degrees in product(*(range(18 - 2 * c) for c in delta_types)):
            if len(degrees) == 2 and degrees[0] > degrees[1]:
                continue
            for leaf_count in range(7 - len(degrees)):
                total = sum(degrees) + leaf_count
                if total < 6 - (2 - delta):
                    continue
                grade_sum = 48 - delta + total
                patterns = [(mask, k) for mask in range(1 << len(degrees))
                            for k in range(leaf_count + 1)]
                for rows in combinations_with_replacement(patterns, 6):
                    if sum(k for _, k in rows) != leaf_count:
                        continue
                    if any(sum(bool(mask & (1 << i)) for mask, _ in rows) != edges
                           for i, edges in enumerate(degrees)):
                        continue
                    if sum(not (mask or k) for mask, k in rows) > 2 - delta:
                        continue
                    if sum(max(0, mask.bit_count() + k - 1) for mask, k in rows) > grade_sum - 52:
                        continue
                    adjacency = [254] + [1] * 7 + [0] * 6
                    leaf = 8 + len(degrees)
                    for i, (mask, k) in enumerate(rows, 2):
                        for w in [*(8 + v for v in vertices(mask)), *range(leaf, leaf + k)]:
                            adjacency[i] |= 1 << w
                            adjacency[w] |= 1 << i
                        leaf += k
                    fixed = {0: 4, 1: 8, **{w: (delta_types[w - 8] if w - 8 < len(degrees) else 8)
                                              for w in range(8, 14)}}
                    if any(fixed[w] + adjacency[w].bit_count() > 11 for w in range(8, 14)):
                        continue
                    count_graphs += 1
                    tested, survivors = inspect(adjacency, fixed, [1, 0, 8, 9], {1: {(12, 1 | (63 << 8))}})
                    count_tested += tested
                    surviving.extend(survivors)
    return count_graphs, count_tested, surviving


def old_v_twelve_drop():
    count_graphs = count_tested = 0
    surviving = []
    for q in range(3):
        omissions = [mask for mask in range(16) if mask.bit_count() == 2 - q]
        pairs = [mask for mask in range(16) if mask.bit_count() == 2]
        for delta in combinations_with_replacement(range(3), 4):
            if sum(delta) != 4 - q:
                continue
            for old_rows in combinations_with_replacement(pairs, 4):
                for misses in combinations_with_replacement(omissions, 2):
                    if any(sum(bool(row & (1 << w)) for row in (*old_rows, *misses)) != 1 + 2 * delta[w]
                           for w in range(4)):
                        continue
                    adj = [254] + [1] * 7 + [0] * 6
                    for i, row in enumerate([*old_rows, *misses]):
                        v = i + 4 if i < 4 else i + 8
                        for w in vertices(row):
                            adj[v] |= 1 << (8 + w)
                            adj[8 + w] |= 1 << v
                    for s in range(2, 2 + q):
                        adj[s] |= 3 << 12
                        adj[12] |= 1 << s
                        adj[13] |= 1 << s
                    permitted = [(s, w) for s in range(4, 8) for w in (12, 13) if not (adj[s] & adj[w])]
                    permitted.append((12, 13))
                    fixed = {0: 4, 1: 8, 2: 7 if q else 8, 3: 7 if q == 2 else 8,
                             **{8 + w: 8 - delta[w] for w in range(4)}}
                    for fill in range(1 << len(permitted)):
                        complete = adj.copy()
                        for e in vertices(fill):
                            s, w = permitted[e]
                            if complete[s] & complete[w]:
                                break
                            complete[s] |= 1 << w
                            complete[w] |= 1 << s
                        else:
                            count_graphs += 1
                            tested, survivors = inspect(complete, fixed, [1, 0, 8, 9], {1: {(12, 12 | (15 << 8))}})
                            count_tested += tested
                            surviving.extend(survivors)
    return count_graphs, count_tested, surviving


def old_v_eleven(output):
    count_graphs = 0
    type_domain = [(c, h) for c in range(4, 9) for h in range(8)
                   if 6 <= c + h <= 11 and 2 * c + h <= 17]
    profiles = []
    for types in combinations_with_replacement(type_domain, 4):
        delta = sum(8 - c for c, _ in types)
        grade = sum(c + h for c, h in types)
        if delta <= 4 and grade >= 38:
            profiles.append((types, 4 - delta, grade - 38))
    old_rows_by_degree = {}
    for rows in combinations_with_replacement(range(16), 6):
        degrees = tuple(sum(bool(row & (1 << j)) for row in rows) for j in range(4))
        extra = sum(max(0, row.bit_count() - 1) for row in rows)
        if extra <= 2:
            old_rows_by_degree.setdefault(degrees, []).append((rows, rows.count(0), extra))
    for types, cap, slack in profiles:
        for misses in combinations_with_replacement(range(16), 2):
            missing_short = sum(max(0, 2 - row.bit_count()) for row in misses)
            missing_extra = sum(max(0, row.bit_count() - 2) for row in misses)
            if missing_short > cap or missing_extra > slack:
                continue
            remaining = tuple(h - sum(bool(row & (1 << j)) for row in misses) for j, (_, h) in enumerate(types))
            for old_rows, old_short, old_extra in old_rows_by_degree.get(remaining, []):
                if old_short + missing_short > cap or old_extra + missing_extra > slack:
                    continue
                adj = [254] + [1] * 7 + [0] * 6
                for i, row in enumerate([*old_rows, *misses]):
                    v = i + 2 if i < 6 else i + 6
                    for w in vertices(row):
                        adj[v] |= 1 << (8 + w)
                        adj[8 + w] |= 1 << v
                permitted = [(s, w) for s in range(2, 8) for w in (12, 13) if not (adj[s] & adj[w])]
                permitted.append((12, 13))
                for fill in range(1 << len(permitted)):
                    complete = adj.copy()
                    for e in vertices(fill):
                        s, w = permitted[e]
                        if complete[s] & complete[w]:
                            break
                        complete[s] |= 1 << w
                        complete[w] |= 1 << s
                    else:
                        count_graphs += 1
                        output.write(struct.pack("<14H4B", *complete, *(c for c, _ in types)))
    return count_graphs


def no_old_v_root_thirteen():
    graphs = tested_total = 0
    surviving = []
    for rows in combinations_with_replacement(range(4), 7):
        for u_leaves in range(5):
            for v_leaves in range(5 - u_leaves):
                if u_leaves + sum(bool(row & 1) for row in rows) < 2:
                    continue
                if v_leaves + sum(bool(row & 2) for row in rows) < 2:
                    continue
                for edge in range(1 if 3 in rows else 2):
                    adj = [254] + [1] * 7 + [0] * 6
                    for v, row in enumerate(rows, 1):
                        for w in vertices(row):
                            adj[v] |= 1 << (12 + w)
                            adj[12 + w] |= 1 << v
                    for v in range(8, 8 + u_leaves + v_leaves):
                        w = 12 if v < 8 + u_leaves else 13
                        adj[v] |= 1 << w
                        adj[w] |= 1 << v
                    if edge:
                        adj[12] |= 1 << 13
                        adj[13] |= 1 << 12
                    fixed = {0: 4, **{v: 7 for v in range(1, 8)}, **{v: 8 for v in range(8, 12)}}
                    graphs += 1
                    tested, survivors = inspect(adj, fixed, [0, 1, 8, 12], {0: {(13, 254 | (15 << 8))}})
                    tested_total += tested
                    surviving.extend(survivors)
    return graphs, tested_total, surviving


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("family", choices=["eleven", "twelve-keep", "twelve-drop", "thirteen", "root-thirteen"])
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    if args.export:
        if args.family != "eleven":
            parser.error("Only the eleven family has an export mode")
        with args.export.open("wb") as output:
            print(json.dumps({"projections": old_v_eleven(output)}))
    elif args.family == "eleven":
        parser.error("eleven requires --export PATH for the compiled checker")
    elif args.family == "thirteen":
        tested, survivors = old_v_thirteen()
        print(json.dumps({"projections": 1, "labels": tested, "survivors": survivors}))
    else:
        graphs, tested, survivors = {"twelve-keep": old_v_twelve_keep, "twelve-drop": old_v_twelve_drop,
                                     "root-thirteen": no_old_v_root_thirteen}[args.family]()
        print(json.dumps({"projections": graphs, "labels": tested, "survivors": survivors}))
