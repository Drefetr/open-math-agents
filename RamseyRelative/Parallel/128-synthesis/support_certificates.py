"""Finite checks for SupportCertificates. No search over Ramsey orders."""
from itertools import combinations, product
from random import Random
from seed_payment import conflicts, subsets

rng = Random(151)


def safe(s, f):
    return not any(e <= s for e in f)


def tokens(x, menu, h, support):
    return {(x, i) for i in range(1, h+2)} if support and x in menu else {(x, 0)}


def deleted(q, menu, d, h, v):
    return {x for x in v if (tokens(x, menu, h, True) <= q if x in d
                            else any(t[0] == x for t in q))}


def check_tokens():
    v = set(range(9))
    menu = set(range(5))
    for h in (1, 2, 7):
        pool = list(set().union(*(tokens(x, menu, h, s) for x in v for s in (0, 1))))
        for _ in range(300):
            d = set(rng.sample(sorted(menu), rng.randrange(1, 6)))
            q = set(rng.sample(pool, rng.randrange(len(pool)+1)))
            z = deleted(q, menu, d, h, v)
            assert len(z)+h*len(z & d) <= len(q)
            for x in v-z:
                assert tokens(x, menu, h, True)-q
                if x not in d:
                    assert tokens(x, menu, h, False)-q


def check_rows():
    # One bank of six points. Every selected terminal pair can use its
    # original start. Some also have an alternative tip outside the bank.
    bank = frozenset(range(6))
    x = 6
    ends = frozenset(range(7, 13))
    v = bank | ends | {x, 13, 14}
    edges = {frozenset(e) for e in [(x, i) for i in bank] +
             [(i, i+7) for i in bank] +
             [(i, i+8) for i in (0,)] +
             [(i, i+1) for i in (7,)] + [(13, 7), (13, 8), (13, 14)]}
    f = conflicts(v, edges)
    assert safe(bank, f)
    assert all(frozenset((x, p)) in f for p in bank)
    cap = max(len(s) for s in subsets(v) if safe(s, f))
    rows = [s | {x} for s in subsets(v-bank-{x})
            if len(s)+1 >= cap and safe(s | {x}, f)]
    assert rows
    uses_deleted_start = False
    for s in rows:
        for z in subsets(bank):
            if not safe(s, conflicts(v-z, edges)):
                continue
            for starts in combinations(sorted(bank), 5):
                resources = []
                for e in f:
                    if not e <= (s-{x}) | set(starts) or not e & set(starts):
                        continue
                    terminals = e-bank
                    assert 1 <= len(terminals) <= 2 and terminals <= s-{x}
                    if len(terminals) == 1:
                        resources.append(terminals)
                    else:
                        tips = {u for u in v-z-terminals if terminals | {u} in f}
                        assert tips
                        resources.extend(terminals | {u} for u in tips)
                        uses_deleted_start |= bool(e & z)
                assert resources and all(not q & z for q in resources)
    assert uses_deleted_start


def module(j):
    x, leaf, z = 0, 1, 2
    p = set(range(3, 3+2*j))
    q = set(range(3+2*j, 3+4*j))
    v = p | q | {x, leaf, z}
    pairs = [(i, i+1) for i in range(3+2*j, 3+4*j, 2)]
    edges = {frozenset(e) for e in [(x, leaf)] + [(x, i) for i in p] +
             [(i, i+2*j) for i in p] + pairs + [(z, i) for i in q]}
    f = conflicts(v, edges)
    assert {e for e in f if len(e) == 3} == {frozenset((a, b, z)) for a, b in pairs}
    assert safe(p | {leaf}, f) and safe(q | {x}, f)
    assert all(frozenset((x, i)) in f for i in p | {leaf})
    return x, z, v, edges, pairs


def separation():
    # The common tip and its leaf are accounted for once, outside modules.
    for j, h in ((3, 1), (3, 2), (4, 2)):
        x, z, v, edges, pairs = module(j)
        assert 2*j >= 3+h+1
        f = conflicts(v, edges)
        after = conflicts(v-{z}, edges)
        best = [0, 0, 0]
        for s in subsets(v-{z}):
            if not safe(s, f):
                continue
            score = len(s)+h*(x in s)
            best[0] = max(best[0], len(s))
            if x not in s or not any({a, b} <= s for a, b in pairs):
                best[1] = max(best[1], score)
            if safe(s, after):
                best[2] = max(best[2], score)
        assert best == [2*j+1]*3
        # Check the actual twin construction on one module by direct rank.
        copies = set(range(max(v)+1, max(v)+1+h))
        expanded = edges | {e-{x} | {c} for e in edges if x in e for c in copies}
        w = (v-{z}) | copies
        cf = conflicts(w, expanded)
        assert max(len(s) for s in subsets(w) if safe(s, cf)) == 2*j+1
        for m in (2, 9, 100):
            assert m*best[2]+1 == m*(2*j+1)+1 and h*m-1 > 0


def check_filling():
    # Synthetic banks with two-terminal records. Test the greedy
    # extraction even with adversarial reuse of terminals across banks.
    for l, h, t in product((1, 2, 4), (1, 3), (1, 3)):
        k = 3*l*t + l*(h+1)
        for _ in range(20):
            s = rng.randint(2, 12)
            d = rng.randrange(h*s)
            spent = [set() for _ in range(s)]
            bad = set()
            for _ in range(l):
                # A partial injection leaves <= s+d starts uncovered.
                order = list(range(k*s))
                rng.shuffle(order)
                terminals = list(range(k*s))
                rng.shuffle(terminals)
                records = [[] for _ in range(s)]
                for i, p in enumerate(order[s+d:]):
                    a = terminals[i]
                    records[p//k].append({a, rng.randrange(k*s)})
                for y in range(s):
                    got = 0
                    for ends in records[y]:
                        if not ends & spent[y]:
                            spent[y].update(ends)
                            got += 1
                            if got == t:
                                break
                    if got < t:
                        bad.add(y)
            assert len(bad) < s


if __name__ == "__main__":
    check_tokens()
    check_rows()
    check_filling()
    separation()
    print("support certificates: token prices, surviving tips, joint filling and separation passed")
