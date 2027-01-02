"""Small physical controls for ExternalBank. No numerical Ramsey inputs."""
from itertools import combinations
from fractions import Fraction as Q

from shared_diamond_payments import forbidden, safe, sets, top
from support_price import supports


def reserve_control():
    # First member has two spines with six tips each and a short list.
    # Later members consume tips on both before the threshold is reached.
    initial = set(range(6))
    pools = [set(range(6, 12)), set(range(12, 18)), {18, 19}]
    v = initial | set.union(*pools)
    edges = set()
    for i, pool in enumerate(pools):
        spine = {2*i, 2*i+1}
        edges.add(frozenset(spine))
        for z in pool:
            edges.update(frozenset((x, z)) for x in spine)
    permanent, taken, tracked = set(), set(), {}
    consumed = Q(0)
    k = 2
    bank = [initial, {7, 13}, {8, 9, 14}, {15}]
    paid = 0
    for member in bank:
        temporary = {min(a-taken) for a in tracked.values()}
        weight = {x: sum((Q(1, len(a)) for a in tracked.values() if x in a), Q(0))
                  for x in v-taken}
        host = v-taken-permanent-temporary
        assert member <= host and safe(member, forbidden(host, edges))
        consumed += sum(weight[x] for x in member)
        taken |= member
        for e, tips in supports(host, edges).items():
            if e <= member:
                assert tips and not tips & member
                if len(tips) <= k:
                    permanent.add(min(tips))
                else:
                    tracked[e] = tips
        for e, a in list(tracked.items()):
            if a & permanent:
                del tracked[e]
            elif 2*len(a-taken) <= len(a):
                permanent.add(min(a-taken))
                paid += 1
                del tracked[e]
        assert paid <= 2*consumed
        assert not permanent & taken
    assert paid == 2 and consumed == 1
    assert not tracked
    for member in bank:
        for s in sets(member):
            assert safe(s, forbidden(s | permanent, edges))
    # Disjoint safe sets by themselves do not protect the earlier edge.
    tri = {0, 1, 6}
    assert safe({0, 1}, forbidden(tri, edges))
    assert not safe({0, 1}, forbidden({0, 1}, edges))


def probe_control():
    # Verify the event used by the short-list argument for all probe outcomes.
    v = set(range(7))
    edges = set(map(frozenset, [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3),
                                (4, 5), (4, 6), (5, 6)]))
    lists = supports(v, edges)
    checked = 0
    for q in sets(v):
        fs = forbidden(v-q, edges)
        for t in sets(v-q):
            if not safe(t, fs):
                continue
            for e, tips in lists.items():
                if e <= t:
                    assert tips-q and not tips & t
                    checked += 1
    return checked


def outgoing(x, y, fs):
    return [f for f in fs if f <= x | y and len(f & y) == 1 and f & x]


def packing(rows):
    if not rows:
        return []
    r = rows[0]
    skip = packing(rows[1:])
    take = [r]+packing([z for z in rows[1:] if not z & r])
    return max(skip, take, key=len)


def orientations():
    # Each independent component is a diamond with one reserve tip or a bare edge.
    # Choices of the repeated shore differ between components.
    v = set(range(10))
    edges = set(map(frozenset, [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3),
                                (4, 5), (4, 6), (5, 6), (4, 7), (5, 7), (8, 9)]))
    fs = forbidden(v, edges)
    c = len(next(iter(top(v, fs))))
    a, b, reserve = {0, 1, 6, 8}, {2, 4, 5, 9}, {3, 7}
    assert safe(a, forbidden(a | reserve, edges))
    assert safe(b, forbidden(b | reserve, edges))
    assert len(packing(outgoing(a, b, fs))) == len(packing(outgoing(b, a, fs))) == 2
    for x in sets(a):
        for y in sets(b):
            left, right = packing(outgoing(x, y, fs)), packing(outgoing(y, x, fs))
            removed = set().union(*left, *right)
            assert safe((x | y)-removed, fs)
            assert len(x)+len(y)-c <= 3*(len(left)+len(right))
    # Test actual adversarial row choices with several columns on a separate graph.
    # Four disjoint six-cycles allow choices of seven out of eight labels.
    # Compute the cap componentwise, without listing subsets of 24 points.
    bank = [set() for _ in range(3)]
    fs, c = set(), 0
    for offset in range(0, 24, 6):
        v = set(range(offset, offset+6))
        edges = {frozenset((offset+x, offset+(x+1) % 6)) for x in range(6)}
        part = forbidden(v, edges)
        fs |= part
        c += len(next(iter(top(v, part))))
        for j in range(3):
            bank[j].update([offset+j, offset+j+3])
    assert 2*7 > c
    for l in range(3):
        bad = [x for x in bank
               if any(sum(bool(outgoing(set(sub), y, fs)) for y in bank if x != y)
                      <= l for sub in combinations(x, 7))]
        assert len(bad) <= 2*l+1


if __name__ == "__main__":
    reserve_control()
    orientations()
    print("ExternalBank passed. Surviving edge occurrences:", probe_control())
