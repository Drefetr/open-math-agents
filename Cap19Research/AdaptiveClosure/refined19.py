"""Exact closure checks on six fixed histograms at cap 19, order 147.

Run python3 -B refined19.py with assertions enabled. No solver is needed.
A terminal degree row aggregates multiplicities over both comparison sides.
Every run uses the intrinsic floors q=19, beta=16. The four integer files
also support other q in integer19.py. The two pair files were found by
integer search and satisfy the earlier optional projected inequalities.

This checks arithmetic on profiles, with no assertion that they describe
actual graphs. Rejecting all six does not exhaust the parameter domain.
"""

from fractions import Fraction
import json
from pathlib import Path

from cert import payment, terms
from comparison import active_possible
from erosion import score, violations
from integer19 import EXPECTED, capacity_bounds, joint_discount, reserved_peak
from pressure import extended, untouched
from profile_check import check_failure, read
from variable import distinct, schedule_payment, variable

# Same columns as integer19.EXPECTED at q=19. The initial reserve and energy
# of pair59 happen to agree with integer59 despite different active rows.
PAIRS = {
    "pair59": (52950, 2082, 676, 664, 698, 708, 708, 724, 728),
    "pair60": (57257, 2343, 732, 720, 774, 784, 784, 800, 800),
}

# Support, nonterminal length, width, reserve, excess, active load,
# untagged and tagged degree sums, score maximum, joint price,
# routeMean demand and the upper bound from the terminal degrees.
REGRESSION = {
    "integer59": (59, 18, 4596, 512, 240, 1530, 2854, 1014, 11, 16, 48907, 46392),
    "integer61": (61, 18, 4570, 526, 246, 1584, 2788, 1080, 11, 20, 48855, 46110),
    "integer62": (62, 19, 4556, 532, 248, 1612, 2722, 1066, 11, 18, 52882, 50768),
    "integer70": (70, 23, 4430, 606, 270, 1830, 2438, 1050, 10, 20, 70246, 88308),
    "pair59":    (59, 18, 4596, 512, 240, 1530, 2854, 1014, 11, 16, 48907, 46392),
    "pair60":    (60, 19, 4592, 514, 240, 1560, 2792, 1000, 11, 16, 52939, 50960),
}


def route_mean(C, q, beta, s, k):
    """RouteMean.lean, with the inner division taken before the outer one."""
    A = 4*C - 16
    value = q*A + 2*beta
    for i in range(1, k+1):
        size, length = s-k+i, q+i
        assert size >= length >= 2
        extra = 2*(q-1)*(2*size+length)*(beta+8*i)//size
        value = A*length + (length*value + extra)//(length-1)
    return value


def cover(active, q, beta, k):
    """Upper bound for JointCover by enumerating every allowed triple.

    A twelve-vertex loss uses eleven extra positions, a larger split loss
    uses twelve, and whole loss uses q-1. Prices are chosen after the counts.
    Only the two displayed price triples are needed on these inputs.
    """
    gap = len(active)-q-k
    assert gap >= 0

    def premium(u, v, w):
        total = 0
        for _, _, _, _, marked in active:
            e = marked-8
            split = e-e%2
            whole = 2*e-(beta+beta%2-8)
            total += max(0, min(8, split)-u, split-v, whole-w)
        return total

    prices = [(8, v, 14, premium(8, v, 14)) for v in (8, 10)]
    assert prices[1][-1] == 0
    triples = [(a, b, t) for a in range(gap//11+1)
               for b in range((gap-11*a)//12+1)
               for t in range((gap-11*a-12*b)//(q-1)+1) if a+b+t <= k]
    if len(active) == 70:
        # The single fixed price (8,10,14) is sufficient for this proof.
        assert max(8*a+10*b+14*t for a, b, t in triples) == 20
    return max(min(a*u+b*v+t*w+extra for u, v, w, extra in prices)
               for a, b, t in triples)


def capacity70(active, q, beta, k, sigma, discount):
    """Three prices at zero offset suffice, without forecasting or erasure data."""
    assert (len(active), q, beta, k, sigma, discount) == (70, 19, 16, 23, 70, 20)

    def capacities(r):
        return [min(w-8, (r+2*(11-b+a))//3) for _, _, b, a, w in active]

    # At score at most r-1 the surviving energy and order are bounded above
    # by these whole-support sums. Testing each position makes the strict
    # comparison at every transition explicit.
    price1 = sum(max(0, x) for x in capacities(-2))
    price2 = sum(max(0, x) for x in capacities(-5))
    count = sum(x >= 0 for x in capacities(-11))
    assert (price1, price2, count) == (132, 87, 13)
    schedule = []
    for i in range(k):
        if i < 9:
            assert price1 < beta+8*(k-i)
            schedule.append(-1)
        elif i < 15:
            assert price2 < beta+8*(k-i)
            schedule.append(-4)
        else:
            assert count < q+k-i
            schedule.append(-10)
    assert sum(schedule) == -113
    # Both stopping rules pay at least sixteen. Use no exterior peak.
    return 16+2*(30*k+sum(schedule)-sigma-discount)


def previous(prof, active, inactive, available, M, E, U):
    """Replay the earlier projected tests, including those optional in integer19."""
    (C, n, q, beta, _), s, k, weights = read(prof)
    demand = payment(C, q, beta, s, k)
    room = check_failure(prof)  # two directions, every source-local offset
    assert room == (k+q)*available + 2*(k+1)*M + 2*(q-1)*E - demand
    slack, tagged, deficiency, charge = extended(prof)
    assert slack == Fraction(room, k+q) and min(tagged, deficiency, charge) >= 0
    assert not untouched(prof) and not untouched(prof, weighted=True)
    assert not violations(prof) and not distinct(prof)["rejected"]

    # Elementary degree, parity, density and retained-neighbour checks.
    assert all(z == w for _, z, b, a, w in active)
    assert all(z == 0 for _, z, b, a, w in inactive)
    assert all(sum(row[j] for row in active) % 2 == 0 for j in (3, 4))
    assert sum(b-a for _, z, b, a, w in inactive) % 2 == 0
    sides = [sorted(row[1] for row, m in weights if len(row) == 2 and row[0] == group
                    for _ in range(int(m)//2)) for group in (0, 1)]
    assert [len(x) for x in sides] == [n-s, s-k-1]
    assert sum(map(sum, sides)) % 2 == 0
    low = sorted(row[2]-row[3] for row in inactive)
    high = sorted(row[2] for row in inactive)
    assert all(a <= b <= c for a, b, c in zip(low, sides[0], high))
    L, rho = s-k, min(C-8, n-k-q)
    T = sum(3*w+2*b for _, z, b, a, w in active)
    assert (3*(8*q+beta)-2*rho*L)*s*(s-1) <= (T-2*rho*s)*L*(L-1)
    assert all(active_possible(C, n, s, k, z+b, w, a, 134, 134)
               for _, z, b, a, w in active)

    basic = schedule_payment(prof, max_excess=True, exterior=True, peak=True, parity=False)
    assert basic["upper"] == available and not basic["rejected"]
    charged = schedule_payment(prof, max_excess=True, exterior=True, inactive_budget=True)
    taxed = variable(prof, inactive_budget=True)
    assert not taxed["rejected"]
    scores = capacity_bounds(active, C, q, beta, taxed["thresholds"])
    cap = charged["lower"] + 2*(sum(scores)-charged["rsum"])
    old_discount = joint_discount(active, q, beta, k)
    joint = cap + 2*(charged["budget"] - taxed["sigma"] - old_discount)
    assert U == 2*(sum(high)-sum(sides[0]))
    h = reserved_peak(active, q, k, U//2)
    saved = joint + 2*sum(max(0, 2*(h-C+8)-r) for r in scores)
    last = saved + max(0, 16+4*min(6, h)-charged["last"])
    return (demand, room, basic["lower"], charged["lower"], cap, joint, saved, last, available)


def check(name):
    data = json.loads(Path(__file__).with_name(name+".json").read_text())
    assert data["params"][:2] == [19, 147] and data["params"][3:] == [16, True]
    # Some earlier files store a q=21 sensitivity case. Use only q=19 here.
    prof = dict(data, params=[19, 147, 19, 16, True])
    (C, n, q, beta, _), s, k, weights = read(prof)
    assert "D" not in prof and all(m.denominator == 1 and m > 0 for _, m in weights)
    assert all(m % 2 == 0 for row, m in weights if len(row) == 2)
    rows = [row for row, m in weights if len(row) == 5 for _ in range(int(m))]
    active, inactive = [row for row in rows if row[0]], [row for row in rows if not row[0]]
    assert len(rows) == n and len(active) == s and k > 0
    W, M, E, *_ = map(sum, zip(*(terms(C, n, s, row) for row in rows)))
    A = sum(z+2*b for _, z, b, a, w in active)
    D0, D1 = (sum(row[1]*int(m) for row, m in weights if len(row) == 2 and row[0] == group)
              for group in (0, 1))
    available = W-D0-D1
    U = W-A-D0
    old = previous(prof, active, inactive, available, M, E, U)
    if name in PAIRS:
        assert old == PAIRS[name] and max(old[2:-1]) <= available
    else:
        assert old == EXPECTED[s, q]

    maximum = max(score(C, row) for row in active)
    discount = cover(active, q, beta, k)
    demand = route_mean(C, q, beta, s, k)
    # Ignore the nonnegative drop of internal bare mass in both load cuts.
    upper = (k+q)*(4*(A-D1)-available-32*(k+1)) + 2*(k+1)*M
    assert (s, k, W, M, E, A, D0, D1, maximum, discount, demand, upper) == REGRESSION[name]
    if name == "integer70":
        lower = capacity70(active, q, beta, k, E-beta-8*k, discount)
        assert lower == 990 and lower > available
        cut, right = "capacity", available
    else:
        # H <= excess at a live row. The first maximising deletion has
        # excess at least 11 and all other selected excesses are nonnegative.
        assert maximum == 11 and all(score(C, row) <= row[4]-8 for row in active)
        lower = 16*(k+1) + 2*maximum
        right = 2*(A-D1)-available
        assert right == available-2*U and lower > right
        assert demand > upper
        cut = "first"
    print(name, old[-2], available, discount, cut, lower, right, demand, upper)


if __name__ == "__main__":
    print("profile prior_floor available loss_budget cut lower upper mean_demand mean_upper")
    for name in REGRESSION:
        check(name)
