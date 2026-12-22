"""Filter the two-entrant root projections with necessary low and ordinary counts."""

from collections import Counter
from dataclasses import dataclass
from pathlib import Path
from argparse import ArgumentParser
import json


ALL = (1 << 14) - 1
FLOOR = {9: 52, 10: 63, 11: 74, 12: 84, 13: 95}
RESIDUAL = {11: 8, 12: 3, 13: 0}


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def independent_masks(adj, available=ALL, current=0):
    if not available:
        yield current
        return
    bit = available & -available
    v = bit.bit_length() - 1
    other = available ^ bit
    yield from independent_masks(adj, other, current)
    yield from independent_masks(adj, other & ~adj[v], current | bit)


@dataclass(frozen=True, slots=True)
class Option:
    n: int
    mask: int
    r: int
    f: int
    raw: int
    capped: int


class Projection:
    def __init__(self, row):
        self.row = row
        self.adj = row['adjacency']
        self.c = row['c']
        self.h = [a.bit_count() for a in self.adj]
        self.b = [h + c for h, c in zip(self.h, self.c)]
        self.pure = {0, *(v for v in range(14) if (self.b[v], self.c[v]) in {(9, 8), (10, 7), (11, 6)})}
        self.low_good = self.pure | {v for v in range(14) if (self.b[v], self.c[v]) == (8, 8)
                                     or ((self.b[v], self.c[v]) == (9, 7) and not self.adj[0] & (1 << v))}
        self.rows = []
        for mask in independent_masks(self.adj):
            t = mask.bit_count()
            chosen = tuple(vertices(mask))
            hh = [(a & mask).bit_count() for a in self.adj]
            outside = tuple(vertices(ALL ^ mask))
            excess = sum(max(0, hh[v] - 2) for v in outside)
            shortage = sum(max(0, 2 - hh[v]) for v in outside)
            raw = sum(self.b[v] for v in chosen)
            delta = sum(8 - self.c[v] for v in chosen)
            self.rows.append((mask, t, chosen, hh, excess, shortage, raw, delta))

    def options(self, v, triple=0, append=None):
        root_fixed = v == 0 and append is None
        b, h, c = self.b[v], self.h[v], self.c[v]
        for mask, t, chosen, hh, excess, shortage, high_raw, delta in self.rows:
            if mask & (1 << v) or root_fixed and mask != self.row['selected']:
                continue
            old = hh[v]
            lost = h - old
            free = shortage - max(0, 2 - old)
            for n in ([12] if root_fixed else range(max(9, b + bool(append) + lost, t), 14)):
                moves = n - b - bool(append)
                if t > h + (append == 'any') + 2 * moves - lost:
                    continue
                r = self.row['retained'] if root_fixed else max(0, c - moves + lost)
                if t + r > n:
                    continue
                if triple & (1 << v) and triple & mask and r >= c:
                    continue
                outside_extra = excess - max(0, old - 2) + max(0, old + r - 2)
                if triple and mask & triple == triple:
                    outside_extra += 1
                slack_raw = high_raw + 5 * (n - t) - outside_extra - FLOOR[n]
                if slack_raw < 0:
                    continue
                ord_def = sum(14 - self.b[w] for w in chosen if w in self.pure)
                slack_ord = 17 * n - 134 - ord_def - outside_extra
                slack = min(slack_raw, slack_ord)
                cap = 5 * n + 28 + t - r - delta - FLOOR[n]
                if slack < 0 or cap < free:
                    continue
                yield Option(n, mask, r, max(0, r - min(cap, slack + free)), slack, cap)

    def check(self):
        entrants = self.row['selected'] & ~self.adj[0]
        assert entrants.bit_count() == 2
        marks = [v for v in range(14) if self.b[v] >= 7]
        triple = 0
        while True:
            old = (len(self.pure), len(self.low_good), triple)
            for v in marks:
                if v not in self.pure and not any(self.options(v, triple, append='any')):
                    self.pure.add(v)
                    self.low_good.add(v)
                if v not in self.low_good and not any(self.options(v, triple, append='low')):
                    self.low_good.add(v)
            if all(v in self.low_good for v in vertices(entrants)):
                triple = 1 | entrants
            if old == (len(self.pure), len(self.low_good), triple):
                break
        options = {v: list(self.options(v, triple)) for v in marks}
        if empty := [v for v in marks if not options[v]]:
            return ('terminal', empty), triple, options
        while True:
            exclusive = [min(o.f for o in options[v]) if v in options else 0 for v in range(14)]
            if sum(self.c) + 4 * sum(exclusive) > 265:
                return ('incidence', exclusive), triple, options
            repeat = False
            for v, ways in options.items():
                keep = []
                for o in ways:
                    if o.n in RESIDUAL:
                        needed = sum(max(0, below - (14 - o.n) * bool(o.mask & (1 << w)))
                                     for w, below in enumerate(exclusive) if w != v)
                        if needed > 5 * (o.n - o.mask.bit_count()) - o.r + RESIDUAL[o.n]:
                            continue
                    keep.append(o)
                if not keep:
                    return ('cover', v), triple, options
                if len(keep) < len(ways):
                    repeat = True
                    options[v] = keep
            if not repeat:
                return ('pass', exclusive), triple, options


def read_rows(path):
    data = path.read_bytes()
    text = data.decode('utf-16') if data.startswith(b'\xff\xfe') else data.decode('utf-8-sig')
    return [json.loads(line) for line in text.splitlines() if line.startswith('{')]


def main():
    parser = ArgumentParser()
    parser.add_argument('input', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    stats = Counter()
    out = []
    for row in read_rows(args.input):
        projection = Projection(row)
        (result, detail), triple, options = projection.check()
        tag = tuple((projection.b[v], projection.c[v]) for v in vertices(row['selected'] & ~row['adjacency'][0]))
        stats[result, bool(triple), tag] += 1
        if result == 'pass':
            out.append({**row, 'triple': triple, 'F': detail, 'pure': sorted(projection.pure),
                        'low_good': sorted(projection.low_good),
                        'counts': {v: len(ways) for v, ways in options.items()}})
    print(json.dumps({'inputs': sum(stats.values()), 'survivors': len(out), 'outcomes': {
        key: sum(value for (result, _, _), value in stats.items() if result == key)
        for key in sorted({result for result, _, _ in stats})
    }}))
    args.output.write_text(json.dumps(out, separators=(',', ':')), encoding='utf-8')


if __name__ == '__main__':
    main()
