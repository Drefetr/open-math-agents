"""Exact arithmetic replay of the trajectory inequalities at cap 20, order 162.

No optimiser is used here. See README.md for the graph hypotheses.
The search program uses the same coefficient matrices.
"""
import json
from pathlib import Path
import numpy as np
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "Cap19Research/AdaptiveClosure"))
from cert import Z, terms, types


C, N, Q, BETA = 20, 162, 20, 16
PEAKS = range(-21, 13)
THRESHOLDS = range(-20, 13)
SIGNED = {"u", "v", "inactive"}
LIMIT = 10_000_000
DEFAULT = Path(__file__).with_name("prices162.json")
INT = np.int64


class Domain:
    """One column per inequality. Each column is a sum bounded from below."""

    def __init__(self, cap=C, order=N, *, q=Q, beta=BETA):
        self.q, self.beta = q, beta
        if not (2 <= q <= order and cap >= 9):
            raise ValueError("Need a nonempty grid, positive width and q >= 2")
        self.cap, self.order = C, N = cap, order
        self.width = width = C-8
        self.peaks = range(3-2*width, width+1)
        self.thresholds = range(self.peaks.start+1, width+1)
        self.cells = [(s, k) for s in range(q, N+1) for k in range(s-q+1)]
        self.s, self.k = np.array(self.cells, dtype=INT).T
        s, k = self.s, self.k
        self.counts = np.stack([s-k-1, k, np.ones_like(s), N-s, 2*(N-s), 2*(s-k-1)], axis=1)
        gap = s-q-k
        base = beta + 8*k
        discount = (C-8)*(gap//11) + max(0, C-beta)*(gap//(q-1))

        active = [i for i in types(C) if i[0]]
        inactive = [i for i in types(C) if not i[0]]
        # A survivor has no current degree data. A deletion has current
        # marked excess e, current bare degree B and score H = 3e+2B-2(C-8).
        choices = [(i, e, B) for i, (_, z, b, a, w) in enumerate(active)
                   for e in range(w-7) for B in range(b-a, b+1)]
        ix, e, B = np.array([(i, 0, 0) for i in range(len(active))] +
                            choices + choices, dtype=INT).T
        self.first = len(active)
        self.final = len(active) + len(choices)
        pre = (np.arange(len(ix)) >= self.first) & (np.arange(len(ix)) < self.final)
        erased = np.arange(len(ix)) >= self.first
        self.score = 3*e + 2*B - 2*width
        _, z, b, a, w = np.array(active, dtype=INT)[ix].T
        x, h = w-8, b-a
        self.exterior = h[:self.first]
        initial = 3*x + 2*b - 2*width
        charge = 16*erased + 2*e + 4*B

        # Only G and H of the inactive rows depend on the support size.
        active_terms = np.array([terms(C, N, 0, i) for i in active], dtype=INT)[ix]
        inactive_terms = np.array([terms(C, N, 0, i) for i in inactive], dtype=INT)
        self.G = np.zeros((N+1, len(inactive)), dtype=INT)
        self.H = np.zeros_like(self.G)
        for size in range(q, N+1):
            self.G[size], self.H[size] = np.array(
                [terms(C, N, size, i)[4:6] for i in inactive], dtype=INT).T
        self.degrees = np.arange(C+1, dtype=INT)
        self.deficiency = np.array([[-Z(C, N-1-k, d) for d in range(C+1)]
                                    for k in range(N-q+1)], dtype=INT)

        columns = {}

        def put(name, A=0, I=0, idle=0, tag=0, rhs=0, threshold=None):
            columns[name] = (A + np.zeros(len(ix), dtype=INT),
                             I + np.zeros(len(inactive), dtype=INT),
                             idle, tag, rhs + np.zeros_like(s), threshold)

        # The three signed columns are identities. The terminal coefficient
        # multiplies the degree. The Z column uses -deficiency separately.
        put("u", active_terms[:, 6], inactive_terms[:, 6])
        put("v", active_terms[:, 7], inactive_terms[:, 7])
        put("inactive", -(2*h + z-w)*erased, inactive_terms[:, 0], -1)
        put("Z")
        put("paid", active_terms[:, 0]-charge, inactive_terms[:, 0], -1, -1)
        # Twice the bare degree at deletion minus the initial degree and
        # the exterior degree counts contacts with active survivors in sum.
        put("bare", (2*B-b-h)*erased)
        put("F", active_terms[:, 3], inactive_terms[:, 3], rhs=3*base)
        put("G", active_terms[:, 4])
        put("H", active_terms[:, 5])
        put("root", x, rhs=base)
        put("energy", x-2*e*pre, rhs=base-discount)
        # Survivor eligibility is added at the actual peak m.
        put("reserve", rhs=q-1)
        for r in self.thresholds:
            early = pre & (self.score >= r)
            late = pre & ~early
            cap = np.clip((r-1+2*(width-h))//3, 0, x)
            weight = np.clip((initial-r+3)//3, 0, x)
            for name, values in (("c", np.where(early, 8, cap)),
                                 ("t", np.where(early, 8+a, x-weight))):
                put(f"{name}{r}", values, rhs=base, threshold=r)
                put(f"{name}s{r}", values-2*e*late, rhs=base-discount, threshold=r)

        self.names = tuple(columns)
        self.index = {name: j for j, name in enumerate(columns)}
        act, off, idle, tag, rhs, cut = zip(*columns.values())
        self.A = np.stack(act, axis=1)
        self.I = np.stack(off, axis=1)
        self.idle, self.tag = np.array(idle, dtype=INT), np.array(tag, dtype=INT)
        self.rhs = np.stack(rhs, axis=1)
        self.cut = np.array([-99 if t is None else t for t in cut], dtype=INT)
        self.check_range()

    def check_range(self):
        # Fixed small domain, checked before any price multiplication.
        # Bound a dot product by sum of absolute values, then allow for
        # the six group totals, RHS and incremental threshold removals.
        arrays = (self.A, self.I, self.G, self.H, self.rhs, self.deficiency,
                  self.idle, self.tag, self.degrees)
        assert all(a.dtype == INT and int(a.min()) >= -250000 and int(a.max()) <= 250000
                   for a in arrays)
        assert int(self.counts.min()) >= 0 and int(self.counts.sum(axis=1).max()) <= 3*self.order
        assert 4*(3*self.order+1)*(len(self.names)+4)*250000*LIMIT < 2**63

    def prices(self, direction):
        if type(direction) is not dict or not direction:
            raise ValueError("expected a nonempty price dictionary")
        for name, value in direction.items():
            if (name not in self.index or type(value) is not int or abs(value) > LIMIT
                    or (value < 0 and name not in SIGNED)):
                raise ValueError(f"invalid price {name} = {value!r}")
        return np.array([direction.get(name, 0) for name in self.names], dtype=INT)

    def margins(self, direction):
        """One exact lower bound minus upper bound for each (peak, cell)."""
        p = self.prices(direction)
        N = self.order
        at = self.index
        a = self.A @ p
        rhs = self.rhs @ p
        off = self.I @ p + self.G*p[at["G"]] + self.H*p[at["H"]]
        cost = self.deficiency*p[at["Z"]]
        idle = cost + self.degrees*(self.idle @ p)
        tag = cost + self.degrees*(self.tag @ p)
        constant = ((N-self.s)*off.max(axis=1)[self.s]
                    + 2*(N-self.s)*idle.max(axis=1)[self.k]
                    + 2*(self.s-self.k-1)*tag.max(axis=1)[self.k])
        result = []
        for m in self.peaks:
            # A single direction gives a family. Discard every r <= m
            # from BOTH sides, leaving only valid threshold inequalities.
            for j in np.flatnonzero((self.cut == m) & (p != 0)):
                a -= self.A[:, j]*p[j]
                rhs -= self.rhs[:, j]*p[j]
            survivor = a[:self.first] + (2*self.exterior <= m+2*self.width)*p[at["reserve"]]
            pre = a[self.first:self.final][self.score[self.first:self.final] >= m]
            last = a[self.final:][self.score[self.final:] <= m]
            upper = (constant + (self.s-self.k-1)*survivor.max()
                     + self.k*pre.max() + last.max())
            result.append(rhs-upper)
        return np.stack(result)


def verify_prices(dom, path, expected=None):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    data = json.loads(Path(path).read_text())
    assert data["parameters"] == [dom.cap, dom.order, dom.q, dom.beta]
    assert list(dom.thresholds) == data["thresholds"]
    prices = data["directions"]
    assert type(prices) is list and prices
    best = dom.margins(prices[0])
    arg = np.ones_like(best)
    for j, direction in enumerate(prices[1:], 2):
        values = dom.margins(direction)
        arg[values > best] = j
        np.maximum(best, values, out=best)
    mi, ci = np.unravel_index(best.argmin(), best.shape)
    s, k = dom.cells[ci]
    m = dom.peaks[mi]
    if best[mi, ci] <= 0:
        raise ArithmeticError(f"uncovered cell s={s}, k={k}, m={m}")
    print(f"limiting direction {arg[mi, ci]}, {len(prices)*best.size} comparisons")
    if expected is not None:
        assert (len(prices), len(dom.cells), best.size) == expected[0]
        assert (s, k, m, arg[mi, ci], best[mi, ci]) == expected[1]
    print(f"{len(prices)} directions cover {len(dom.cells)} pairs and {len(dom.peaks)} peaks")
    print(f"{best.size} cells, minimum integer margin {best[mi, ci]} at s={s}, k={k}, m={m}")


def verify(path=DEFAULT):
    expected = ((81, 10296, 350064), (67, 25, -15, 46, 35395))
    verify_prices(Domain(), path, expected if Path(path).resolve() == DEFAULT.resolve() else None)


if __name__ == "__main__":
    verify()
