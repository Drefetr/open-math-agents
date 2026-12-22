"""Necessary terminal and incidence tests for order 67 with fourteen highs."""

from itertools import product


SIZE = 14
ALL = (1 << SIZE) - 1
FLOOR = {9: 52, 10: 63, 11: 74, 12: 84, 13: 95}
RESIDUAL = {11: 8, 12: 3, 13: 0}


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def independent_masks(adj, left=ALL, support=0):
    if not left:
        yield support
        return
    bit = left & -left
    v = bit.bit_length() - 1
    other = left ^ bit
    yield from independent_masks(adj, other, support)
    yield from independent_masks(adj, other & ~adj[v], support | bit)


def edge_assignments(available: int, targets, triangles):
    """Yield masks meeting exact count rows and omitting at least one edge per triangle.

    Each target is a pair of an available-edge mask and its required count.
    Each triangle is a mask of three available edges.
    """
    targets = tuple(targets)
    triangles = tuple(triangles)

    def search(on, off):
        while True:
            force_on, force_off = on, off
            for mask, want in targets:
                have = (mask & on).bit_count()
                undecided = mask & ~(on | off)
                rest = undecided.bit_count()
                if want < have or want > have + rest:
                    return
                if want == have:
                    force_off |= undecided
                elif want == have + rest:
                    force_on |= undecided
            for triangle in triangles:
                have = (triangle & on).bit_count()
                if have == 3:
                    return
                if have == 2:
                    force_off |= triangle & ~on
            if force_on & force_off:
                return
            if (force_on, force_off) == (on, off):
                break
            on, off = force_on, force_off

        undecided = available & ~(on | off)
        if not undecided:
            yield on
            return
        branch = min((mask & undecided for mask, _ in targets if mask & undecided),
                     key=int.bit_count, default=undecided)
        edge = branch & -branch
        yield from search(on, off | edge)
        yield from search(on | edge, off)

    yield from search(0, 0)


class Projection:
    def __init__(self, adj, fixed, x_supports):
        self.adj = adj
        self.fixed = fixed
        self.x_supports = x_supports
        self.x_mask = (1 << len(x_supports)) - 1
        # A marked terminal can be fixed to one support or to several allowed supports.
        allowed_x_supports = tuple((support,) if isinstance(support, int) else support
                                   for support in x_supports)
        self.h = [row.bit_count() for row in adj]
        self.domains = [
            (known,) if known >= 0 else
            tuple(c for c in range(8) if 6 <= h + c <= 11
                  and h + 2 * c <= 17 and (h + c != 11 or c >= 5))
            for h, known in zip(self.h, fixed)
        ]
        self.rows = []
        self.mark_rows = [[] for _ in adj]
        for support in independent_masks(adj):
            t = support.bit_count()
            if t > 13:
                continue
            chosen = tuple(vertices(support))
            cross = tuple((row & support).bit_count() for row in adj)
            outside = tuple(vertices(ALL ^ support))
            excess = sum(max(0, cross[v] - 2) for v in outside)
            shortage = sum(max(0, 2 - cross[v]) for v in outside)
            pure_cost = 4 * (support & self.x_mask).bit_count()
            self.rows.append((t, support, chosen, pure_cost))
            for mark in outside:
                if mark < len(allowed_x_supports) and support not in allowed_x_supports[mark]:
                    continue
                kept = cross[mark]
                lost = self.h[mark] - kept
                off_excess = excess - max(0, kept - 2)
                off_shortage = shortage - max(0, 2 - kept)
                self.mark_rows[mark].append((len(self.rows) - 1, kept, lost, off_excess, off_shortage))

    def labels(self):
        yield from product(*self.domains)

    def _support_values(self, c):
        b = [h + lows for h, lows in zip(self.h, c)]
        grades = [sum(b[v] for v in chosen) for _, _, chosen, _ in self.rows]
        deficits = [sum(8 - c[v] for v in chosen) for _, _, chosen, _ in self.rows]
        return b, grades, deficits

    def optimistic_at(self, marks):
        """Check named fixed marks with the best available grades on their supports."""
        marks = tuple(marks)
        if any(self.fixed[v] < 0 for v in marks):
            raise ValueError("Optimistic terminal marks must have fixed labels")
        if not all(self.domains):
            return False
        # Raising an unmarked label increases support grade and lowers its deficit.
        # The mark's fixed label leaves its move and retention bounds unchanged.
        c = tuple(max(domain) for domain in self.domains)
        b, grades, deficits = self._support_values(c)
        return all(next(self._terminal_options(v, b, c, grades, deficits), None) is not None
                   for v in marks)

    def classify(self, c, *, foreign_cover=False):
        """Return the first failed necessary test and its weighted incidence bound."""
        b, grades, deficits = self._support_values(c)
        options = {}
        for v, grade in enumerate(b):
            if grade < 7:
                continue
            options[v] = list(self._terminal_options(v, b, c, grades, deficits))
            if not options[v]:
                return "terminal", 0

        low_incidence = sum(c)
        while True:
            exclusive = {v: min(o[3] for o in choices) for v, choices in options.items()}
            weighted = low_incidence + 4 * sum(exclusive.values())
            if weighted > 265:
                return "incidence", weighted
            if not foreign_cover:
                return "survives", weighted

            # Any actual terminal must cover the exclusive lows certified at
            # the other marks. Deleting impossible rows can raise those bounds.
            changed = False
            for v, choices in options.items():
                remaining = []
                for n, support, retained, bound in choices:
                    if n in RESIDUAL:
                        demand = sum(max(0, f - (SIZE - n) * bool(support & (1 << w)))
                                     for w, f in exclusive.items() if w != v)
                        capacity = 5 * (n - support.bit_count()) - retained + RESIDUAL[n]
                        if demand > capacity:
                            continue
                    remaining.append((n, support, retained, bound))
                if not remaining:
                    return "cover", weighted
                if len(remaining) < len(choices):
                    options[v] = remaining
                    changed = True
            if not changed:
                return "survives", weighted

    def _terminal_options(self, mark, b, c, grades, deficits):
        h = self.h[mark]
        for index, kept, lost, off_excess, off_shortage in self.mark_rows[mark]:
            t, support, _, pure_cost = self.rows[index]
            orders = (12,) if mark < len(self.x_supports) else range(max(9, b[mark] + lost, t), 14)
            for n in orders:
                moves = n - b[mark]
                if lost > moves or t > h + 2 * moves - lost:
                    continue
                retained = max(0, c[mark] - moves + lost)
                if t + retained > n:
                    continue
                excess = off_excess + max(0, kept + retained - 2)
                floor = FLOOR[n]
                low_slack = min(grades[index] + 5 * (n - t) - excess - floor,
                                17 * n - 134 - pure_cost - excess)
                cap = 5 * n + 28 + t - retained - deficits[index] - floor
                if low_slack >= 0 and cap >= off_shortage:
                    exclusive = max(0, retained - min(cap, low_slack + off_shortage))
                    yield n, support, retained, exclusive
