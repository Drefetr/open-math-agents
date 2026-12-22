"""Replay the four remaining V-omitting roots with seven X and a sole V."""

import argparse
from collections import Counter
import json

import Order67FourteenHighSevenXSoleVBroad as replay
from Order67TerminalScreen import Projection


INDEX = {key: tuple(p for p in choices if p.types != 'RC')
         for key, choices in replay.NARROW_INDEX.items()}
INDEX = {key: choices for key, choices in INDEX.items() if choices}
COARSE = {key[:3] for key in INDEX}
LOW_BY_DEGREE = {3: 7, 4: 6, 5: 6}
EXPECTED = {
    '4AA:2': dict(row_patterns=3, column_normalized=184545, cuts=4514, graphs=110744,
                  x_terminal=110538, supports=238, witness=144, terminal=2690,
                  incidence=632, cover=115),
    '4AD:1': dict(row_patterns=1, column_normalized=46817, cuts=2311, graphs=22696,
                  x_terminal=22644, supports=58, witness=38, c_weight=20,
                  terminal=342, incidence=104, cover=4),
    '4AC:1': dict(row_patterns=1, column_normalized=107412, cuts=5164, graphs=28043,
                  x_terminal=27998, supports=90, witness=30, short_c_weight=30),
    '3AAA:1': dict(row_patterns=1, column_normalized=86661, cuts=2713, graphs=9066,
                   x_terminal=8899, supports=172, witness=130, terminal=1032,
                   incidence=614, cover=111),
}


def screen(adj, degrees, supports, stats):
    selected = 0
    for support in supports:
        selected |= support.mask
    fixed = (8,) * 8 + tuple(LOW_BY_DEGREE[degrees[v]] if selected & (1 << v) else -1
                             for v in replay.OTHER)
    foreign = sum(2 + sum(8 - fixed[v] for v in replay.vertices(s.mask)) for s in supports)
    if foreign >= 32 and any(s.c and (s.mask & replay.X_MASK).bit_count() == 4 for s in supports):
        stats['short_c_weight'] += 1
        return
    if foreign >= 34 and any(s.c for s in supports):
        stats['c_weight'] += 1
        return

    masks = tuple(s.mask for s in supports)
    projection = Projection(adj, fixed, masks)
    for v in replay.OTHER:
        if degrees[v] == 6 and (foreign >= 30 or adj[v] & replay.X_MASK):
            projection.domains[v] = tuple(c for c in projection.domains[v] if c != 5)
        if foreign >= 34 and degrees[v] == 5:
            projection.domains[v] = tuple(c for c in projection.domains[v] if c != 6)
    if not projection.optimistic_at(v for v, c in enumerate(fixed) if c >= 0):
        stats['optimistic'] += 1
        return
    for c in projection.labels():
        result, weight = projection.classify(c, foreign_cover=True)
        if result == 'survives':
            raise ValueError(f'Surviving label: {tuple(adj)}, {masks}, {c}, {weight}')
        stats[result] += 1


def run(name, *, trace=False):
    stats = Counter()
    for partial, root, outside in replay.root_cuts(name, stats):
        for adj in replay.completions(partial, outside):
            stats['graphs'] += 1
            if trace and stats['graphs'] % 50000 == 0:
                print(json.dumps(dict(root=name, **stats)), flush=True)
            degrees = tuple(row.bit_count() for row in adj)
            options = [(root,)]
            for mark in replay.X[1:]:
                allowed = tuple(s for s in replay.terminal_options(adj, degrees, mark, 4,
                                                                   index=INDEX, coarse=COARSE)
                                if replay.compatible(0, root, mark, s))
                if not allowed:
                    stats['x_terminal'] += 1
                    break
                options.append(allowed)
            else:
                for supports in replay.compatible_supports(options):
                    stats['supports'] += 1
                    if replay.discarded_pairing(adj, supports):
                        stats['witness'] += 1
                        screen(adj, degrees, supports, stats)
    if stats != EXPECTED[name]:
        raise ValueError(f'Unexpected census at {name}: {dict(stats)}')
    print(json.dumps(dict(root=name, **stats, survivors=0)), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('profile', nargs='?', choices=EXPECTED)
    parser.add_argument('--trace', action='store_true')
    args = parser.parse_args()
    for profile in (args.profile,) if args.profile else EXPECTED:
        run(profile, trace=args.trace)
