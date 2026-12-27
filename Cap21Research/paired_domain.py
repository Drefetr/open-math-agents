"""Integer paired prices at the actual cap, order and witness parameters.

The arithmetic is independent of any particular packing or table layout.
The host bill and comparison floor are those of the shared scalar domain.
"""
import numpy as np

from replay import Domain
from cert import types


class PairedDomain(Domain):
    def __init__(self, cap, order, *, q=20, beta=16):
        super().__init__(cap, order, q=q, beta=beta)
        _, m, b, a, q = np.array([r for r in types(cap) if r[0]]).T
        self.widths = m + 2*b
        self.seven = 7 + m - q + 2*b
        # A selected row has q-7 choices of e and a+1 choices of B.
        exterior = (m-q).repeat((q-7)*(a+1))
        self.marked = np.r_[np.zeros_like(m), exterior, exterior]
        assert self.marked.shape == self.score.shape
        assert np.all((self.seven <= self.widths) & (self.widths <= 2*cap))

    def peaks_for(self, prices, credit):
        """Delete thresholds on both sides when r <= m."""
        p = self.prices(prices)
        idx = self.index
        rhs = self.rhs @ p
        active = self.A @ p
        if credit:
            active -= 2*p[idx["paid"]]*self.marked
        off = (self.I @ p + self.G*p[idx["G"]] + self.H*p[idx["H"]]).max(1)
        height = self.score[self.first:self.final]
        for m in self.peaks:
            for j in np.flatnonzero((self.cut == m) & (p != 0)):
                active -= self.A[:, j]*p[j]
                rhs -= self.rhs[:, j]*p[j]
            stay = active[:self.first] + (2*self.exterior <= m+2*self.width)*p[idx["reserve"]]
            pre = active[self.first:self.final][height >= m].max()
            last = active[self.final:][height <= m].max()
            yield m, rhs, stay, pre, last, off

    def attached(self, prices, penalty=0):
        """Directly maximise over the two degrees, before using exterior credit."""
        self.prices(prices)
        assert type(penalty) is int and 0 <= penalty <= 2*prices.get("paid", 0)
        assert 2*penalty <= prices.get("bare", 0)
        tag = self.deficiency*prices.get("Z", 0) - self.degrees*prices.get("paid", 0)
        idle = (tag - self.degrees*prices.get("inactive", 0)).max(1)
        # Enumerate every ordered pair in [0,C]^2, grouped by degree sum.
        by_sum = []
        for t in range(2*self.cap+1):
            line = tag[:, max(0, t-self.cap):min(self.cap+1, t+1)]
            by_sum.append((line + line[:, ::-1]).max(1))
        pairs = np.stack(by_sum)
        if penalty:
            extra = np.array([
                (pairs[:w+1] - penalty*np.maximum(0, v-np.arange(w+1))[:, None]).max(0)
                for w, v in zip(self.widths, self.seven)])
        else:
            extra = np.maximum.accumulate(pairs, 0)[self.widths]
        s, k = self.s, self.k
        margins = []
        for _, rhs, stay, pre, last, off in self.peaks_for(prices, False):
            upper = ((self.order-s)*(off[s] + 2*idle[k]) + k*pre + last
                     + (s-k-1)*(stay[:, None]+extra).max(0)[k])
            margins.append(rhs-upper)
        return np.stack(margins)

    def certificate(self, item):
        """Compute an upper bound for every group and check every scalar margin."""
        p, pen, lines = item["p"], item["pen"], item["lines"]
        pv = self.prices(p)
        assert type(pen) is int and 0 <= pen <= 2*p.get("paid", 0) and 2*pen <= p.get("bare", 0)
        # Domain.check_range bounds the base dot products. Even 3*order copies
        # of the additional line and fee terms fit within its safety factor.
        assert lines and all(type(v) is int and abs(v) <= 10**9 for line in lines for v in line)
        assert all(slope >= -pen for slope, _ in lines)
        tag = self.deficiency*p.get("Z", 0) - self.degrees*p.get("paid", 0)
        idle = (tag - self.degrees*p.get("inactive", 0)).max(1)
        shift = np.maximum.reduce([(tag-self.degrees*r).max(1)-b for r, b in lines])
        cost = np.minimum.reduce([2*b + r*(self.seven if r < 0 else self.widths)
                                  for r, b in lines])
        s, k = self.s, self.k
        gap = s-self.q-k
        columns, margins = [], []
        for m, rhs, stay, pre, last, off in self.peaks_for(p, True):
            # Independent reconstruction of the two packed target columns.
            K = 3*p.get("F", 0) + p.get("root", 0) + p.get("energy", 0) + sum(pv[self.cut > m])
            J = p.get("energy", 0) + sum(pv[j] for j, name in enumerate(self.names)
                                         if self.cut[j] > m and name[:2] in ("cs", "ts"))
            assert np.array_equal(rhs, K*(self.beta+8*k)
                                  - J*(self.width*(gap//11) +
                                       max(0, self.cap-self.beta)*(gap//(self.q-1)))
                                  + (self.q-1)*p.get("reserve", 0))
            bound = (stay+cost).max()
            margins.append(rhs - (s-k-1)*(bound+2*shift[k]) - k*pre - last
                           - (self.order-s)*(off[s]+2*idle[k]))
            columns.append([bound, pre, last, K, J])
        values = np.array(columns).T.tolist() + [x.tolist() for x in (off, idle, shift)]
        fields = dict(zip("stay pre last K J off idle shift".split(), values))
        return {**item, **fields}, np.stack(margins)
