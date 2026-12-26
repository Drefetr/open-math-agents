"""Check the limiting cell with Python integers and inspect fixed-price omissions."""
import json
from collections import Counter

import numpy as np

from cert import Z, terms, types
from trajectory import DEFAULT, Domain, THRESHOLDS


def limiting_cell(price):
    """Recompute the six maxima without the matrix code or the terminal shortcut."""
    s, k, m = 33, 13, -10
    L = 16+8*k
    assert s == k+20  # both discounts vanish
    p = Counter(price)
    levels = [r for r in THRESHOLDS if r > m]

    def cuts(r, c, t, late):
        return (p[f"c{r}"]*c + p[f"t{r}"]*t
                + p[f"cs{r}"]*(c-late) + p[f"ts{r}"]*(t-late))

    target = L*(3*p["F"] + p["root"] + p["energy"]) + 19*p["reserve"]
    target += sum(cuts(r, L, L, 0) for r in levels)
    # Each role contributes (price, row, current excess, current bare degree).
    best = {}

    def add(role, value, row, e=None, B=None):
        if role not in best or best[role][0] < value:
            best[role] = (value, row, e, B)

    for row in types(19):
        live, z, b, a, w = row
        W, _, x, F, G, H, u, v, _ = terms(19, 147, s, row)
        host = (p["paid"]*W + p["u"]*u + p["v"]*v + p["F"]*F
                + p["G"]*G + p["H"]*H + (p["root"]+p["energy"])*x)
        if not live:
            add("idle", host+p["inactive"]*W, row)
            continue
        h = b-a
        initial = 3*x+2*b-22
        c = {r: max(0, min(x, (r-1+2*(11-h))//3)) for r in levels}
        t = {r: x-max(0, min(x, (initial-r+3)//3)) for r in levels}
        regular = sum(cuts(r, c[r], t[r], 0) for r in levels)
        add("stay", host + regular + (2*h <= m+22)*p["reserve"], row)
        for e in range(x+1):
            for B in range(h, b+1):
                peak = 3*e+2*B-22
                pay = host - p["inactive"]*(2*h+z-w) - p["paid"]*(16+2*e+4*B)
                if peak <= m:
                    add("last", pay+regular, row, e, B)
                if peak >= m:
                    value = pay - p["energy"]*2*e
                    value += sum(cuts(r, 8, 8+a, 0) if peak >= r
                                 else cuts(r, c[r], t[r], 2*e) for r in levels)
                    add("pre", value, row, e, B)
    for d in range(20):
        tagged = -p["Z"]*Z(19, 146-k, d) - p["paid"]*d
        add("d0", tagged-p["inactive"]*d, d)
        add("d1", tagged, d)
    count = {"stay": s-k-1, "pre": k, "last": 1, "idle": 147-s,
             "d0": 2*(147-s), "d1": 2*(s-k-1)}
    total = sum(n*best[key][0] for key, n in count.items())
    assert (target, total) == (53152380, 53124866)
    print("Tightest cell (33,13,-10), direction 41 in file order")
    for key in count:
        print(key, count[key], "times", *best[key])
    print("target", target, "upper", total, "difference", target-total)


def omissions(prices):
    """Only remove coefficients, with no refit or claim of necessity."""
    dom = Domain()
    for label, omit in (("none", lambda key: False),
                        ("inactive", lambda key: key == "inactive"),
                        ("suffix cuts", lambda key: key.startswith(("cs", "ts")))):
        margins = (dom.margins({k: v for k, v in p.items() if not omit(k)}) for p in prices)
        best = next(margins)
        for grid in margins:
            np.maximum(best, grid, out=best)
        print("Omitted", label, "uncovered", np.count_nonzero(best <= 0),
              "min margin", best.min())


if __name__ == "__main__":
    prices = json.loads(DEFAULT.read_text())["directions"]
    limiting_cell(prices[40])
    omissions(prices)
