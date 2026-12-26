"""Check integral histograms at literal cap 19 and order 147.

The input need not come from a graph. Each additional paper test uses only
necessary conditions, with no guessed deletion order or fixed erased pool.
"""
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path

from cert import payment, terms
from comparison import active_possible
from erosion import violations
from pressure import extended, untouched
from profile_check import check_failure, read, slacks
from variable import variable, distinct, schedule_payment


def capacity_bounds(active, C, q, beta, thresholds):
    """Maximum-score floors using the minimum live size and energy."""
    s, k = len(active), len(thresholds)

    def enough(i, r):
        bounds = sorted((min(w-8, (r+2*(C-8-b+a))//3)
                         for _, z, b, a, w in active), reverse=True)[:s-i]
        return (sum(x >= 0 for x in bounds) >= q+k-i and
                sum(max(0, x) for x in bounds) >= beta+8*(k-i))

    return [next(r for r in range(h, C-7) if enough(i, r))
            for i, h in enumerate(thresholds)]


def joint_discount(active, q, beta, k):
    """Try every pair of counts. Whole losses use the largest excesses first."""
    assert q >= 12 and beta >= 8
    gap = len(active)-q-k
    e = sorted((w-8 for _, z, b, a, w in active), reverse=True)
    whole_cost = beta-8 + beta % 2
    return max(sum(2*x-whole_cost for x in e[:t]) +
               sum(x-x%2 for x in e[t:t+l])
               for t in range(min(k, gap//(q-1))+1)
               for l in range(min(k-t, (gap-t*(q-1))//11)+1))


def reserved_peak(active, q, k, budget):
    """Force a bare-degree floor at one live vertex that is never erased.

    Only called with no marked contacts between active and inactive vertices.
    """
    h = sorted(b-a for _, z, b, a, w in active)
    for cut in sorted(set(h)):
        eligible = sum(x <= cut for x in h)
        if eligible >= q-1:
            available = h[:eligible-(q-1)] + h[eligible:]
            if sum(available[:k+1]) <= budget:
                return cut
    raise ValueError("insufficient inactive budget for any deleted pool")


# k, W, M, E, F, G, H, per-side degree sums (untagged, tagged),
# spare tagged load, deficiency slack, non-parity variable cost.
TOTALS = {
    70: (23, 4430, 606, 270, 600, 2, 252, 1219, 525, 234, 172, 20),
    62: (19, 4556, 532, 248, 504, 2, 124, 1361, 533, 4, 0, 9),
    61: (18, 4570, 526, 246, 480, 0, 118, 1394, 540, 2, 56, 8),
    59: (18, 4596, 512, 240, 520, 0, 62, 1427, 507, 0, 44, 8),
}


def check(p):
    (C, n, q, beta, tight), s, k, weights = read(p)
    assert (C, n, beta, tight) == (19, 147, 16, True) and q in (19, 21)
    assert all(m > 0 and m.denominator == 1 for _, m in weights) and "D" not in p
    steps, W, M, E, F, G, H, idle, tag, delta, saving, cost = TOTALS[s]
    assert k == steps
    room = check_failure(p)  # includes both incidence directions
    assert extended(p) == (Fraction(room, k+q), delta, saving, 0)
    assert not untouched(p) and not untouched(p, weighted=True) and not violations(p)
    assert not distinct(p)["rejected"]
    rows = [i for i, m in weights if len(i) == 5 for _ in range(int(m))]
    sums = [sum(x) for x in zip(*(terms(C, n, s, i) for i in rows))]
    assert sums == [W, M, E, F, G, H, 0, 0, 0]
    active = [i for i in rows if i[0]]
    inactive = [i for i in rows if not i[0]]
    assert all(z == w for _, z, b, a, w in active)
    assert all(z == 0 for _, z, b, a, w in inactive)
    assert all(t % 2 == 0 for t in (sum(i[3] for i in active), sum(i[4] for i in active),
                                   sum(i[2]-i[3] for i in inactive)))
    assert all(m % 2 == 0 for i, m in weights if len(i) == 2)
    per_side = [sorted(i[1] for i, m in weights if len(i) == 2 and i[0] == group
                       for _ in range(int(m/2))) for group in [0, 1]]
    assert [len(x) for x in per_side] == [n-s, s-k-1]
    assert list(map(sum, per_side)) == [idle, tag] and (idle+tag) % 2 == 0
    low = sorted(i[2]-i[3] for i in inactive)
    high = sorted(i[2] for i in inactive)
    assert all(a <= b <= c for a, b, c in zip(low, per_side[0], high))
    available = W-2*(idle+tag)
    demand = payment(C, q, beta, s, k)
    assert room == (k+q)*available + 2*(k+1)*M + 2*(q-1)*E - demand

    # Projection of the Lean cuts including LastFloor.of_few.
    base = variable(p, parity=False, use_D=False)
    assert base["cost"] == cost and base["sigma"] == slacks(p)[9] == E-beta-8*k
    certified = schedule_payment(p, max_excess=True, exterior=True, peak=True,
                                 parity=False, use_D=False)
    assert certified["upper"] == available and not certified["rejected"]
    peak = certified["lower"]

    # Additional paper tests. First use the minimum exterior degree at the last
    # step so that each improvement can be seen separately.
    charged = schedule_payment(p, max_excess=True, exterior=True, inactive_budget=True)
    taxed = variable(p, inactive_budget=True)
    scores = capacity_bounds(active, C, q, beta, taxed["thresholds"])
    capacity = charged["lower"] + 2*(sum(scores)-charged["rsum"])
    joint = base["sigma"] + joint_discount(active, q, beta, k)
    combined = capacity + 2*(charged["budget"]-joint)
    budget = sum(high)-idle
    h = reserved_peak(active, q, k, budget)
    reserved = combined + 2*sum(max(0, 2*(h-C+8)-r) for r in scores)
    last = reserved + max(0, 16+4*min(6, h)-charged["last"])

    # Independent earlier paper tests, used as additional diagnostics only.
    L, rho = s-k, min(C-8, n-k-q)
    T = sum(3*w+2*b for _, z, b, a, w in active)
    assert (3*(8*q+beta)-2*rho*L)*s*(s-1) <= (T-2*rho*s)*L*(L-1)
    assert all(active_possible(C, n, s, k, z+b, w, a, 134, 134)
               for _, z, b, a, w in active)
    results = (demand, room, peak, charged["lower"], capacity, combined, reserved, last, available)
    print(s, k, q, *results)
    return active, results


def failing_choice(p,A):
    # The host histogram does not prescribe which rows are erased.
    # Illustrate why a separately prescribed pool changes the problem.
    D=[([1,w,19-w,a,w],c) for w,a,c in
       [(8,5,5),(9,4,1),(10,3,1),(11,2,2),(12,1,2),(17,0,2),(18,0,11)]]
    assert sum(c for _,c in D)==24
    assert not (Counter({tuple(i):c for i,c in D})-Counter(A))
    # Claimed internal D edge counts, with ordinary layer accounting.
    mdd,bdd=66,19
    assert [sum(i[r]*c for i,c in D) for r in (2,3,4)]==[119,38,337]
    assert 2600-2*(119-38)==2438
    assert 4*(119-bdd)+2*(337-mdd)==4430-2438-1050
    restricted=dict(p,D=D,mdd=mdd,bdd=bdd)
    result=distinct(restricted)
    assert result["rejected"]
    print("Example prescribed D fails",result)


# Payment demand, scaled slack, Lean schedule with peak, inactive,
# capacity, joint discount, reservation, reservation with terminal peak, available.
EXPECTED = {
    (70, 19): (75641, 2731, 918, 948, 1082, 1086, 1094, 1114, 942),
    (70, 21): (79524, 1812, 918, 948, 1082, 1086, 1116, 1136, 942),
    (62, 19): (57191, 2201, 736, 724, 756, 770, 770, 782, 768),
    (62, 21): (60361, 1559, 736, 724, 760, 774, 788, 812, 768),
    (61, 19): (52889, 1929, 656, 646, 678, 688, 726, 750, 702),
    (61, 21): (55881, 1325, 656, 646, 688, 698, 796, 820, 702),
    (59, 19): (52950, 2082, 678, 666, 700, 710, 714, 734, 728),
    (59, 21): (56393, 1055, 704, 688, 732, 732, 768, 792, 728),
}


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("s k q demand slack peak inactive capacity joint reserved final available")
    for s in TOTALS:
        p = json.loads(Path(__file__).with_name(f"integer{s}.json").read_text())
        for q in (19, 21):
            profile = dict(p, params=[19, 147, q, 16, True])
            assert p["params"][:2] == [19, 147] and p["params"][3:] == [16, True]
            active, results = check(profile)
            assert tuple(results) == EXPECTED[s, q]
    p = json.loads(Path(__file__).with_name("integer70.json").read_text())
    active = [i for i, m in read(p)[3] if len(i) == 5 and i[0] for _ in range(int(m))]
    failing_choice(p, active)


if __name__ == "__main__":
    main()
