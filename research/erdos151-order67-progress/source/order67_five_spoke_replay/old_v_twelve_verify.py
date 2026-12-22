"""Verify integer low-incidence certificates for the seven-high old-V twelve."""

from dataclasses import dataclass
from pathlib import Path
import json
import sys

ALL = (1 << 14) - 1
P = 1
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


class Projection:
    def __init__(self, record):
        self.record = record
        self.adj = record["adj"]
        self.c = record["c"]
        self.h = [a.bit_count() for a in self.adj]
        self.b = [h + c for h, c in zip(self.h, self.c)]
        self.pure = {v for v in range(14) if (self.b[v], self.c[v]) in {
            (9, 8), (10, 7), (11, 6)}}
        self.low_good = self.pure | {v for v in range(14) if self.c[v] == 8}
        self.old_v = {v for v in vertices(self.adj[0]) if (self.b[v], self.c[v]) == (9, 8)}
        assert 1 in self.old_v
        self.options_data = []
        self.patterns = []
        for mask in independent_masks(self.adj):
            t = mask.bit_count()
            if t <= 5:
                self.patterns.append(mask)
            chosen = tuple(vertices(mask))
            hh = tuple((a & mask).bit_count() for a in self.adj)
            outside = tuple(vertices(ALL ^ mask))
            excess = sum(max(0, hh[v] - 2) for v in outside)
            shortage = sum(max(0, 2 - hh[v]) for v in outside)
            high_sum = sum(self.b[v] for v in chosen)
            delta = sum(8 - self.c[v] for v in chosen)
            self.options_data.append((mask, t, chosen, hh, excess, shortage, high_sum, delta))

    def options(self, v, append=None):
        for mask, t, chosen, hh, excess, shortage, high_sum, delta in self.options_data:
            if mask & (1 << v):
                continue
            if not append and v == 1 and mask != self.record["markSupport"]:
                continue
            kept = hh[v]
            lost = self.h[v] - kept
            free = shortage - max(0, 2 - kept)
            ord_def = sum(14 - self.b[w] for w in chosen if w in self.pure)
            for n in range(max(9, self.b[v] + bool(append) + lost, t), 14):
                # The other old-V twelves and thirteen are excluded in
                # separate replays. Keep the entire auxiliary eleven scope.
                if not append and v in self.old_v and n not in (11, 12):
                    continue
                if not append and v in self.old_v and n == 12 and (t != 7 or not mask & P):
                    continue
                if not append and v == 1 and n != 12:
                    continue
                moves = n - self.b[v] - bool(append)
                if t > self.h[v] + (append == "any") + 2 * moves - lost:
                    continue
                r = max(0, self.c[v] - moves + lost)
                if t + r > n:
                    continue
                ex = excess - max(0, kept - 2) + max(0, kept + r - 2)
                raw = min(high_sum + 5 * (n - t) - ex - FLOOR[n], 17 * n - 134 - ord_def - ex)
                cap = 5 * n + 28 + t - r - delta - FLOOR[n]
                if raw < 0 or cap < free:
                    continue
                f = max(0, r - min(cap, raw + free))
                yield Option(n, mask, r, f, raw)

    def refine(self):
        marks = [v for v in range(14) if self.b[v] >= 7]
        while True:
            prior = (len(self.pure), len(self.low_good))
            for v in marks:
                # A nonbare extra neighbor could be appended to the entire
                # bare neighborhood before any enlargement.
                if v not in self.pure and not any(self.options(v, append="any")):
                    self.pure.add(v)
                    self.low_good.add(v)
                if v not in self.low_good and not any(self.options(v, append="low")):
                    self.low_good.add(v)
            if prior == (len(self.pure), len(self.low_good)):
                break
        options = {v: list(self.options(v)) for v in marks}
        while True:
            if any(not ways for ways in options.values()):
                return "terminal", options, []
            exclusive = [min(o.f for o in options[v]) if v in options else 0 for v in range(14)]
            if sum(self.c) + 4 * sum(exclusive) > 265:
                return "incidence", options, exclusive
            changed = False
            for v, ways in options.items():
                keep = []
                for o in ways:
                    if o.n in RESIDUAL:
                        needed = sum(max(0, f - (14 - o.n) * bool(o.mask & (1 << w)))
                                     for w, f in enumerate(exclusive) if w != v)
                        upper = 5 * (o.n - o.mask.bit_count()) - o.r + RESIDUAL[o.n]
                        if needed > upper:
                            continue
                    keep.append(o)
                changed |= len(keep) != len(ways)
                options[v] = keep
            if not changed:
                return "pass", options, exclusive

    def terms(self, v, o):
        vbit = 1 << v
        out = ALL ^ o.mask ^ vbit
        overfill = [max(0, (m & o.mask).bit_count() - 2) for m in self.patterns]
        rows = {"overfill": (overfill, o.raw),
                "exclusive": ([-int(m == vbit) for m in self.patterns], -o.f)}
        saturated = sum(1 << w for w in vertices(out) if (self.adj[w] & o.mask).bit_count() >= 2)
        added = o.mask & ~self.adj[v]
        moves = o.n - self.b[v]
        all_low_swaps = moves > 0 and not self.adj[v] & ~o.mask and added.bit_count() == 2 * moves
        good = sum(1 << w for w in vertices(added) if w in self.low_good)
        exact_retention = all_low_swaps and good == added
        for s in sorted({out, saturated, *(1 << w for w in vertices(out))} - {0}):
            free = sum(max(0, 2 - (self.adj[w] & o.mask).bit_count()) for w in vertices(s))
            coeff = [a - int(bool(m & vbit) and not m & (o.mask | s))
                     for m, a in zip(self.patterns, overfill)]
            rows[f"saturate-{s}"] = (coeff, o.raw + free - o.r)
            if exact_retention:
                # Every discarded spoke sees a new high bare, so the retained
                # spokes are exactly those whose patterns miss the support.
                contacts = [(m & s).bit_count() if m & vbit and not m & o.mask else 0 for m in self.patterns]
                rows[f"weighted-saturate-{s}"] = ([a + k for a, k in zip(overfill, contacts)], o.raw + free)
        if all_low_swaps:
            rows["loss-upper"] = ([int(bool(m & vbit) and bool(m & added))
                                   for m in self.patterns], moves)
            if good == added:
                rows["losses"] = ([-int(bool(m & vbit) and bool(m & good))
                                    for m in self.patterns], -moves)
            if moves == 1 and good:
                required = good | vbit
                rows["pair"] = ([-int(m & required == required) for m in self.patterns], -1)
            elif moves > 1:
                for w in vertices(good):
                    required = (1 << w) | vbit
                    rows[f"share-{w}"] = ([-int(m & required == required)
                                          for m in self.patterns], -1)
                s = good
                while s:
                    if s.bit_count() >= 2:
                        coeff = [-min(2, (m & s).bit_count()) if m & vbit else 0 for m in self.patterns]
                        rows[f"loss-capacity-{s}"] = (coeff, -s.bit_count())
                    s = (s - 1) & good
        return rows

    def inequalities(self, options, exclusive, wanted):
        rows = {"size-upper": ([1] * len(self.patterns), 53),
                "size-lower": ([-1] * len(self.patterns), -53)}
        for v, c in enumerate(self.c):
            vbit = 1 << v
            degree = [int(bool(m & vbit)) for m in self.patterns]
            rows[f"degree-{v}-upper"] = (degree, c)
            rows[f"degree-{v}-lower"] = ([-x for x in degree], -c)
            if exclusive[v]:
                rows[f"exclusive-{v}"] = ([-int(m == vbit) for m in self.patterns], -exclusive[v])
            if v not in options:
                continue
            if not any(name.startswith(f"{v}-") for name in wanted):
                continue
            ways = options[v]
            families = [self.terms(v, o) for o in ways]
            if len(families) == 1:
                o = ways[0]
                rows.update({f"{v}-{o.n}-{o.mask}-{k}": row for k, row in families[0].items()})
                continue
            shared = set.intersection(*(set(f) for f in families))
            for k in sorted(shared):
                coeffs, rhs = zip(*(f[k] for f in families))
                # Any option supplies the weaker row because all pattern
                # multiplicities are nonnegative.
                rows[f"{v}-combined-{k}"] = ([min(a) for a in zip(*coeffs)], max(rhs))
        return rows


def verify(rows, weights):
    assert weights and all(type(k) is int and k > 0 for k in weights.values())
    vectors = [([k * a for a in rows[name][0]], k * rows[name][1])
               for name, k in weights.items()]
    left, right = zip(*vectors)
    assert min(map(sum, zip(*left))) >= 0
    rhs = sum(right)
    assert rhs < 0
    return rhs


def main():
    if not __debug__:
        raise RuntimeError("Certificate verification requires Python assertions.")
    records = json.load(sys.stdin)
    source = Path(__file__).with_name("old_v_twelve_certificates.json")
    certificates = json.loads(source.read_text(encoding="utf-8"))
    bounds = []
    assert len(records) == len(certificates) == 27
    for record, certificate in zip(records, certificates):
        assert record == {key: certificate[key] for key in ("adj", "c", "markSupport")}
        projection = Projection(record)
        status, options, exclusive = projection.refine()
        assert status == "pass"
        weights = certificate["weights"]
        rhs = verify(projection.inequalities(options, exclusive, weights), weights)
        assert rhs == certificate["rhs"]
        bounds.append(rhs)
    print(json.dumps({"verified": len(bounds), "rhs": bounds}))


if __name__ == "__main__":
    main()
