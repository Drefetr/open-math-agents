"""Verify the typed residues of the no-X two-high low swap.

Uses the previously excluded append and order-thirteen modes at the root.
Reads the regenerated cover survivors as one JSON array on standard input.
"""

from collections import Counter
from dataclasses import dataclass
import json
import sys


SIZE = 14
ALL = (1 << SIZE) - 1
P = 1
FLOOR = {9: 52, 10: 63, 11: 74, 12: 84, 13: 95}
RESIDUAL = {11: 8, 12: 3, 13: 0}
EXPECTED = {"terminal": 3, "append": 11, "incidence": 15}
PURE_TYPES = {(9, 8), (10, 7), (11, 6), (11, 5)}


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
    support: int
    retained: int
    exclusive: int
    low_excess_budget: int


class Projection:
    def __init__(self, record):
        self.adj = record["adjacency"]
        self.c = record["c"]
        self.selected = record["selected"]
        assert len(self.adj) == len(self.c) == SIZE
        assert all(type(mask) is int and 0 <= mask <= ALL for mask in self.adj)
        assert all(type(c) is int and 0 <= c <= 8 for c in self.c)
        assert type(self.selected) is int and 0 <= self.selected <= ALL
        assert record["order"] == 12 and record["retained"] == 4
        for v, row in enumerate(self.adj):
            assert not row & (1 << v)
            for w in vertices(row):
                assert self.adj[w] & (1 << v) and not self.adj[w] & row
        self.h = [a.bit_count() for a in self.adj]
        self.b = [h + c for h, c in zip(self.h, self.c)]
        assert (self.b[0], self.c[0]) == (11, 5)
        assert all(6 <= b <= 11 and b + c <= 17 and (b != 11 or c >= 5)
                   for b, c in zip(self.b, self.c))
        assert all(self.c[v] <= 7 and (self.b[v], self.c[v]) != (11, 6)
                   for v in vertices(self.adj[0]))
        assert not self.selected & P and not self.adj[0] & ~self.selected
        assert not any(self.adj[v] & self.selected for v in vertices(self.selected))
        self.added = self.selected & ~self.adj[0]
        assert self.added.bit_count() == 2
        self.pure = {v for v in range(SIZE) if (self.b[v], self.c[v]) in PURE_TYPES}
        self.low_good = self.pure | {v for v in range(SIZE) if self.c[v] == 8}
        self.old_a = {v for v in vertices(self.adj[0]) if (self.b[v], self.c[v]) == (10, 7)}
        self.triple = 0
        self.rows = []
        for support in independent_masks(self.adj):
            chosen = tuple(vertices(support))
            crossing = tuple((row & support).bit_count() for row in self.adj)
            outside = tuple(vertices(ALL ^ support))
            excess = sum(max(0, crossing[v] - 2) for v in outside)
            shortage = sum(max(0, 2 - crossing[v]) for v in outside)
            high_sum = sum(self.b[v] for v in chosen)
            deficit = sum(8 - self.c[v] for v in chosen)
            self.rows.append((support, chosen, crossing, excess, shortage, high_sum, deficit))

    def options(self, mark, append=None):
        for support, chosen, crossing, excess, shortage, high_sum, deficit in self.rows:
            if support & (1 << mark) or (not append and mark == 0 and support != self.selected):
                continue
            t = len(chosen)
            kept = crossing[mark]
            lost = self.h[mark] - kept
            free = shortage - max(0, 2 - kept)
            ordinary = sum(14 - self.b[w] for w in chosen if w in self.pure)
            for n in range(max(9, self.b[mark] + bool(append) + lost, t), 14):
                if not append and mark in self.old_a and not (
                    (n, t) in {(11, 5), (12, 7)} and support & P and kept == self.h[mark]
                ):
                    continue
                if not append and mark == 0 and n != 12:
                    continue
                moves = n - self.b[mark] - bool(append)
                if t > self.h[mark] + (append == "any") + 2 * moves - lost:
                    continue
                retained = max(0, self.c[mark] - moves + lost)
                if t + retained > n:
                    continue
                if self.triple & (1 << mark) and self.triple & support and retained == self.c[mark]:
                    continue
                forced = int(bool(self.triple) and support & self.triple == self.triple)
                high_excess = excess - max(0, kept - 2) + max(0, kept + retained - 2)
                total_low_budget = min(
                    high_sum + 5 * (n - t) - high_excess - FLOOR[n],
                    17 * n - 134 - ordinary - high_excess,
                )
                remaining = total_low_budget - forced
                cap = 5 * n + 28 + t - retained - deficit - FLOOR[n]
                if remaining >= 0 and cap >= free:
                    exclusive = max(0, retained - min(cap, remaining + free))
                    yield Option(n, support, retained, exclusive, total_low_budget)

    def low_swap(self, mark, option):
        moves = option.n - self.b[mark]
        added = option.support & ~self.adj[mark]
        if moves == 0 or self.adj[mark] & ~option.support or added.bit_count() != 2 * moves:
            return None
        good = sum(1 << v for v in vertices(added) if v in self.low_good)
        return moves, good

    @staticmethod
    def compatible(v, option, w, other, swaps):
        for mark, chosen, tested in [(v, option, other), (w, other, option)]:
            low_swap = swaps[mark, chosen]
            if tested.support & (1 << mark) and low_swap is not None:
                moves, good = low_swap
                # The tested support contains the mark and these entrants.
                # At most one assigned entrant per deleted low is free.
                overfill = (tested.support & good).bit_count() - moves
                if overfill > tested.low_excess_budget:
                    return False
        return True

    def refine(self):
        marks = [v for v in range(SIZE) if self.b[v] >= 7]
        while True:
            prior = (len(self.pure), len(self.low_good), self.triple)
            for v in marks:
                if v not in self.pure and not any(self.options(v, append="any")):
                    self.pure.add(v)
                    self.low_good.add(v)
                if v not in self.low_good and not any(self.options(v, append="low")):
                    self.low_good.add(v)
            if all(v in self.low_good for v in vertices(self.added)):
                self.triple = self.added | P
            if prior == (len(self.pure), len(self.low_good), self.triple):
                break

        options = {v: list(self.options(v)) for v in marks}
        while True:
            if any(not ways for ways in options.values()):
                return "terminal"
            exclusive = [min(o.exclusive for o in options[v]) if v in options else 0
                         for v in range(SIZE)]
            if self.triple and exclusive[0] >= 4:
                for w in self.pure:
                    if (w and not self.selected & (1 << w)
                            and not self.adj[w] & self.adj[0] and self.adj[w] & self.added):
                        return "append"
            if sum(self.c) + 4 * sum(exclusive) > 265:
                return "incidence"

            changed = False
            swaps = {(v, o): self.low_swap(v, o) for v, ways in options.items() for o in ways}
            for v, ways in options.items():
                keep = []
                for o in ways:
                    if o.n in RESIDUAL:
                        demand = sum(max(0, f - (14 - o.n) * bool(o.support & (1 << w)))
                                     for w, f in enumerate(exclusive) if w != v)
                        capacity = 5 * (o.n - o.support.bit_count()) - o.retained + RESIDUAL[o.n]
                        if demand > capacity:
                            continue
                    if any(w != v and not any(self.compatible(v, o, w, other, swaps) for other in others)
                           for w, others in options.items()):
                        continue
                    keep.append(o)
                changed |= len(keep) != len(ways)
                options[v] = keep
            if not changed:
                return "unresolved"


def main():
    if not __debug__:
        raise RuntimeError("Projection verification requires Python assertions.")
    records = json.load(sys.stdin)
    assert isinstance(records, list) and len(records) == sum(EXPECTED.values())
    totals = Counter(Projection(record).refine() for record in records)
    assert totals == EXPECTED, totals
    print(json.dumps({"verified": len(records), **EXPECTED}))


if __name__ == "__main__":
    main()
