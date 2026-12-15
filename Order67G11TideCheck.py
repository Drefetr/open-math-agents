"""Replay the arithmetic of the H=24 initial boxes and deletion rules.

The banks are proved from the last deletion back to the first. A reference
uses a one-based index into the next bank. Zero requires an empty child.
The graph lemmas supplying the legal states and payments are separate.
"""

from collections import Counter
from hashlib import sha256
import json
from pathlib import Path


TRIANGLE = (312, 299, 285, 272, 258, 244, 234, 223, 212, 201)
INTERVALS = ((1, 1), (2, 2), (3, 9), (10, 10), (11, 11), (12, 20), (21, 23))
FIRST = (21, 43, 8, 78, 8, 215, 3, 43)


def naturals(xs, n):
    assert type(xs) is list and len(xs) == n
    assert all(type(x) is int and x >= 0 for x in xs), xs
    return tuple(xs)


def ceil(x, n):
    return max(0, (x+n-1)//n)


def ranges(q):
    return (8+2*q, 14+2*q, 18+2*q, 14+2*q, 8+2*q, 8+q, 8)


def check_ranges():
    # At least 21 vertices survive, out of at most 43. Check one extra loss as well as the drop
    # against the actual formula even when a move understates q.
    assert [c for a, b in INTERVALS for c in range(a, b+1)] == list(range(1, 24))
    for q in range(6):
        for (a, b), z in zip(INTERVALS, ranges(q)):
            for c in range(a, b+1):
                for actual in range(q, 6):
                    drop = 8 if c >= 21 else max(8+actual, 8*c+2*actual-2*(c*c//3))
                    assert z <= drop, (q, c, actual)


def narrow(p):
    i, t, T, l, E, U, D, v = p
    l = 2*ceil(max(10 if U <= 4 else 8, l, ceil(14*t, 48), 2*t-10*U), 2)
    E = 2*(max(0, min(E, 5*U, D, 5*T, 99-t-9*i))//2)
    T = max(0, min(T, (E+10*U)//2, 48*E//14, 43, 99-9*i-l))
    debt = min(D, 5*T)
    # Independently project Legal at every possible live count. Setting
    # u to its cap relaxes the constraints involving that parameter.
    for n in range(max(21, t), min(43, p[2])+1):
        low = max(10 if U <= 4 else 8, p[3], ceil(14*n, 48), 2*n-10*U)
        high = min(5*U, 5*n, D, p[4], 99-n-9*i)
        low += low % 2
        high -= high % 2
        if low <= high:
            assert n <= T and l <= low and high <= E and min(D, 5*n) <= debt, p
    return i, t, T, l, E, U, debt, v


def hit(bank, index, child):
    i, t, T, l, E, U, D, v = narrow(child)
    if not index:
        assert T < t or E < l, child
        return
    j, a, b, low, high, cap, debt, value = bank[index-1]
    assert (i == j and a <= t and T <= b and low <= l and E <= high
            and U <= cap and D <= debt and v <= value), (index, child, bank[index-1])


def move_check(p, r, move, bank, stats):
    i, t, T, l, E, U, D, v = p
    q, y, price, links = naturals(move, 4)
    assert q <= y <= 5 and price <= 36-4*y+2*q
    assert links < 1 << (20*len(INTERVALS))
    assert v <= price + 4*TRIANGLE[i], (p, move)
    stats["terminal"] += 1
    for slot, ((a, b), z) in enumerate(zip(INTERVALS, ranges(q))):
        index = (links >> (20*slot)) & 1048575
        assert index <= len(bank), (i, index, slot)
        if r+1 <= b and a+21 <= T and z+8 <= E:
            child = (i+1, max(21, t-b), T-a, 8, E-z, U,
                     max(0, D+5-2*y), max(0, v-price))
            hit(bank, index, child)
            stats["hits" if index else "empty children"] += 1
        else:
            assert index == 0, (p, move, slot)


def sweep(p, choice, moves, bank, stats):
    i, t, T, l, E, U, D, v = p
    r, a, b, m, h = naturals(choice, 5)
    assert r <= 2 and t <= T and l <= E and type(moves) is list
    stats[r] += 1
    if r and a:
        stats['adjusted'] += 1
    if r == 0:
        # Remove the common padding of 25. Check every interior excess
        # as well as the two endpoints and the change of slope.
        m -= 25
        h -= 25
        assert m >= 0
        for e in range(l, E+1):
            assert a*D < t*m - min(T, U, e)*max(0, m-h) + b*e, (p, choice, e)
    else:
        # Both estimates are weakest at the smallest live count and
        # the largest allowed excess and dense count.
        k = 9-r
        dense = min(T, U, E)
        count = max(t-(8*dense+E)//k, ceil(k*t-8*dense, k+5))
        assert count > 0, (p, choice)
    for move in moves:
        move_check(p, r, move, bank, stats)
    for y in range(6):
        for q in range(y+1):
            if r == 0:
                need = a*y < (m if not q else h)+b*q
            else:
                need = ((y-q)*count <= D-l if a else q == 0 and y*count <= D)
            if need:
                assert any(x <= q and z <= y and price <= 36-4*y+2*q
                           for x, z, price, _ in moves), (p, choice, q, y)
                stats["required"] += 1


def cut(box, pos, k):
    assert type(k) is int and box[pos] <= k < box[pos+1], (box, pos, k)
    return (box[:pos+1]+(k,)+box[pos+2:], box[:pos]+(k+1,)+box[pos+1:])


def plan(box, tree, bank, stats):
    p = narrow(box)
    assert type(tree) is list
    if not tree:
        assert p[2] < p[1] or p[4] < p[3], p
        stats["empty plans"] += 1
        return
    tag = tree[0]
    assert type(tag) is int and 0 <= tag <= 2
    if tag == 0:
        _, choice, moves = tree
        sweep(p, choice, moves, bank, stats)
    else:
        _, k, left, right = tree
        low, high = cut(p, 2*tag-1, k)
        stats["splits"] += 1
        plan(low, left, bank, stats)
        plan(high, right, bank, stats)


def narrow_start(s):
    t, T, e, E, d, D, u, U = s
    t = max(t, ceil(d, 5), u, 21)
    e = max(10 if U <= 4 else 8, e, u, 2*t-10*U, ceil(14*t, 48))
    E = max(0, min(E, 99-t, 5*U, D))
    T = max(0, min(T, 99-e, 43, (E+10*U)//2, 48*E//14))
    u = max(u, ceil(e, 5), ceil(2*t-E, 10))
    return t, T, e, E, max(d, e), min(D, 5*T), u, min(U, T, E)


def population(s):
    """Count Initial points directly, independent of the narrowing rules."""
    lo, hi, e, top, d, debt, u, cap = s
    count = 0
    for t in range(max(lo, 21), min(hi, 43)+1):
        for E in range(max(8, e, ceil(14*t, 48)), min(top, 99-t)+1):
            dense = max(0, min(cap, t, E)-max(u, 5 if E <= 9 else 0, ceil(E, 5), ceil(2*t-E, 10))+1)
            count += dense*max(0, min(debt, 5*t)-max(d, E)+1)
    return count


def guide(box, tree, bank, stats):
    s = narrow_start(box)
    t, T, e, E, d, D, u, U = s
    assert type(tree) is list
    if not tree:
        assert t > T or e > E or d > D or u > U
        stats["empty starts"] += 1
        return 0
    if len(tree) == 1:
        # The first successful comparison at this lower corner suffices
        # everywhere in the box since every coefficient is nonnegative.
        rows = ((25, 31*e+10*u+6*d, 32446),
                (30, 23*(t+e)+12*e+18*u+18*d, 39806),
                (25, 13*(t+e)+20*e+17*u+15*d, 33132),
                (30, 20*(t+e)+36*e+17*u+22*d, 40826))
        v = min(ceil(rhs-rest, weight) for weight, rest, rhs in rows)
        assert any(weight*v+rest >= rhs for weight, rest, rhs in rows)
        stats["starts"] += 1
        plan((0, t, T, 8, E, U, D, v), tree[0], bank, stats)
        return population(s)
    j, k, left, right = tree
    assert type(j) is int and 0 <= j <= 3
    low, high = cut(s, 2*j, k)
    return guide(low, left, bank, stats)+guide(high, right, bank, stats)


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    path = Path(__file__).with_name("Order67G11Tide.json")
    raw = path.read_bytes()
    data = json.loads(raw)
    assert set(data) == {"start", "banks"}
    banks = data["banks"]
    assert type(banks) is list and 0 < len(banks) < len(TRIANGLE)
    print(path.name, sha256(raw).hexdigest())
    check_ranges()
    stats = Counter()
    bank = []
    for i in range(len(banks), 0, -1):
        entries = banks[i-1]
        assert type(entries) is list and 0 < len(entries) < 1048576
        current = []
        for fields, tree in entries:
            p = naturals(fields, 8)
            assert p[0] == i
            plan(p, tree, bank, stats)
            current.append(p)
        bank = current
        print("Bank", i, "verified cells", len(bank))
    covered = guide(FIRST, data["start"], bank, stats)
    assert covered == population(FIRST) == population((0, 67, 0, 99, 0, 335, 0, 67))
    print("Initial states", covered, "paid boxes", stats["starts"], "empty boxes", stats["empty starts"])
    print("Rules r=0,1,2", [stats[r] for r in range(3)], "required (q,y) pairs", stats["required"])
    print("Rules using the adjusted shortfall", stats["adjusted"])
    print("Plan splits", stats["splits"], "empty plans", stats["empty plans"])
    print("Terminal payments", stats["terminal"], "triangle floors", TRIANGLE[:len(banks)+1])
    print("Child references", stats["hits"], "empty children", stats["empty children"])


if __name__ == "__main__":
    main()
