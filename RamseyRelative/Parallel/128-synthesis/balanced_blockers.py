"""Finite tests of BalancedBlockers. No Ramsey data or preprint input."""
from fractions import Fraction as Q
from itertools import combinations

from shared_diamond_payments import forbidden, safe, sets, top


def offers(v, edges, original, x, z, t, charge):
    assert x <= z and t <= v-z and safe(t, forbidden(v-z, edges))
    for f in original:
        if not f <= x | t:
            continue
        a, b = f & x, f & t
        assert a and b
        if len(a) == 2:
            yield charge(f, a), b, "pair"
        elif len(b) == 1:
            yield next(iter(a)), b, "bare"
        else:
            for w in v-z-t:
                if b | {w} in original:
                    yield next(iter(a)), b | {w}, "diamond"


def potential(bank):
    return sum((Q(1, j+1) for row in bank.values() for j in range(len(row))), Q(0))


def insert(bank, owner, resources, theta):
    old = potential(bank)
    assert len(bank[owner]) < theta and 1 <= len(resources) <= 3
    for row in bank.values():
        keep = [q for q in row if not q & resources]
        assert len(keep) == len(row) or len(row) >= 6*theta
        row[:] = keep
    bank[owner].append(resources)
    assert potential(bank)-old >= Q(1, 4*theta)
    rows = [q for row in bank.values() for q in row]
    assert len(set().union(*rows)) == sum(map(len, rows))


def balance(v, edges, labels, prices, protected, depth, charge):
    fs = forbidden(v, edges)
    assert safe(labels, fs)
    c = len(next(iter(top(v, fs))))
    bank = {i: [] for i in labels}
    used = set()
    while True:
        order = sorted(labels, key=lambda i: (len(bank[i]), i))
        for j, last in enumerate(order, 1):
            x = set(order[:j])
            theta = len(bank[last])+1
            w = set().union(*(q for row in bank.values() if len(row) < 6*theta
                              for q in row))
            paid = labels if protected else x
            z = paid | w
            b = depth[j]
            assert 1 <= b <= j
            if len(z) >= prices[b]:
                continue
            s = next(iter(top(v-z, forbidden(v-z, edges))))
            if len(s) <= c-b:
                return "drop", used, z
            t = set(sorted(s)[:c-b+1])
            options = list(offers(v, edges, fs, x, z, t, charge))
            assert len({i for i, _, _ in options}) >= j-b+1
            owner, resources, kind = min(options, key=lambda a: (len(bank[a[0]]), a[0]))
            assert not resources & z
            used.add(kind)
            insert(bank, owner, resources, theta)
            break
        else:
            loads = sorted(map(len, bank.values()))
            for j, kj in enumerate(loads, 1):
                e = len(labels) if protected else j
                assert prices[depth[j]]-e <= 3*sum(k for k in loads if k < 6*(1+kj))
                if all(prices[depth[i]] > (len(labels) if protected else i)
                       for i in range(j, len(labels)+1)):
                    lower_sq = min(Q(j*(prices[depth[i]]-(len(labels) if protected else i))**2,
                                     648**2*i**3) for i in range(j, len(labels)+1))
                    assert (1+kj)**2 >= lower_sq
            return "pack", used, bank


def saturate(labels, outside, records):
    """Protected packing from (owner, resources, kind), retaining witness indices."""
    bank = {x: [] for x in labels}
    held = {}
    while True:
        for index, (owner, resources, _) in enumerate(records):
            theta = 1+len(bank[owner])
            donors = {held[v] for v in resources if v in held}
            if any(len(bank[records[i][0]]) < 6*theta for i in donors):
                continue
            assert resources <= outside
            insert(bank, owner, resources, theta)
            for i in donors:
                for v in records[i][1]:
                    del held[v]
            for v in resources:
                held[v] = index
            break
        else:
            return bank, set(held.values())


def nested():
    # A diamond, a triangle on two labels and a bare branch.
    v = set(range(8))
    edges = set(map(frozenset, [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3),
                                (2, 4), (2, 5), (4, 5), (4, 6), (6, 7)]))
    fs = forbidden(v, edges)
    c = len(next(iter(top(v, fs))))
    checks = 0
    for labels in map(set, top(v, fs)):
        out = v-labels
        local = forbidden(out, edges)
        for b in range(1, c+1):
            records = []
            witnesses = []
            for t in sets(out):
                if len(t) < c-b+1 or not safe(t, local):
                    continue
                for item in offers(v, edges, fs, labels, labels, t, lambda f, a: min(a)):
                    records.append(item)
                    witnesses.append(t)
            bank, indices = saturate(labels, out, records)
            for i in indices:
                assert records[i][1] & witnesses[i]
            if b == c:
                assert set().union(*(records[i][1] for i in indices)) == out
            for t in range(1, max(map(len, bank.values()))+2):
                cheap = {x for x in labels if len(bank[x]) < t}
                region = out-set().union(*(q for row in bank.values()
                                          if len(row) < 6*t for q in row))
                local_f = forbidden(region, edges)
                for y in sets(region):
                    if safe(y, local_f):
                        assert len(y) <= c-min(b, len(cheap))
                        if len(y) >= c-b+1:
                            assert safe(y | cheap, fs)
                checks += 1
    # Unequal bare stars test the resource split only. These labels need not be a top.
    for m in (6, 12, 30):
        labels = {0, 1, 2}
        out = set(range(3, m+5))
        records = [(x, frozenset({v}), "bare") for x, v in [(0, 3), (1, 4)]]
        records.extend((2, frozenset({v}), "bare") for v in out-{3, 4})
        bank, _ = saturate(labels, out, records)
        assert len(bank[2]) == m
        if m >= 12:
            assert {x for x in labels if len(bank[x]) < 2} == {0, 1}
            assert set().union(*bank[2]) == out-{3, 4}
    return checks


def checks():
    for theta in range(1, 10):
        bank = {0: [{x} for x in range(6*theta)],
                1: [{-i} for i in range(1, theta)]}
        insert(bank, 1, {0, 1, 2}, theta)
    # Diamond. The pair on the spine is selectable iff the other tip survives.
    v = set(range(4))
    edges = {frozenset(q) for q in combinations(v, 2) if q != (2, 3)}
    fs = forbidden(v, edges)
    assert list(offers(v, edges, fs, {2}, {2}, {0, 1}, None)) == [
        (2, {0, 1, 3}, "diamond")]
    assert not safe({0, 1}, forbidden({0, 1}, edges))
    # A triangle and an isolated bare edge. Use the actual minimum loss prices.
    v = set(range(5))
    edges = set(map(frozenset, [(0, 1), (0, 2), (1, 2), (3, 4)]))
    fs = forbidden(v, edges)
    c = len(next(iter(top(v, fs))))
    ranks = {frozenset(d): len(next(iter(top(v-d, forbidden(v-d, edges)))))
             for d in sets(v)}
    prices = {b: min(len(d) for d, rank in ranks.items() if rank <= c-b)
              for b in range(1, c+1)}
    seen = set()
    tests = 0
    for labels in sets(v):
        if not labels or not safe(labels, fs):
            continue
        for protect in (False, True):
            for limit in range(1, len(labels)+1):
                depth = {i: min(i, limit) for i in range(1, len(labels)+1)}
                for charge in (lambda f, a: min(a), lambda f, a: max(a)):
                    result, kinds, _ = balance(v, edges, labels, prices, protect, depth, charge)
                    assert result == "pack"
                    seen.update(kinds)
                    tests += 1
    assert {"pair", "bare"} <= seen
    # A deliberately too high price must yield an actual rank drop.
    result, _, z = balance(v, edges, {3}, {1: 3}, True, {1: 1}, None)
    assert result == "drop" and len(z) < 3 and ranks[frozenset(z)] <= c-1
    return tests


if __name__ == "__main__":
    print("BalancedBlockers passed. Local packing runs and nested thresholds:", checks(), nested())
