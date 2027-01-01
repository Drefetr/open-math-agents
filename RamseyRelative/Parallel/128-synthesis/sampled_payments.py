"""Finite checks for SampledPayments. No asymptotic thresholds assumed."""
from itertools import combinations
from random import Random
from seed_payment import conflicts, subsets


def safe(a, f):
    return not any(e <= a for e in f)


def project(u, bank, f):
    v = frozenset(x for x in u if safe(bank | {x}, f))
    return v, {e & v for e in f if e <= v | bank}


def replay(v, f, chosen, h, end):
    """One tiny phase. Stop early when no density step is available."""
    aux, rec = set(), set()
    moves = [0, 0]
    while len(v) > end:
        pairs = {e for e in f if len(e) == 2 and e <= v}
        triples = [e for e in f if len(e) == 3 and e <= v and safe(e, aux)]
        links = {x: set().union(*(e-{x} for e in pairs | aux if x in e)) for x in v}
        x = max(sorted(v), key=lambda y: len(links[y]))
        removed = {x}
        if len(links[x]) >= h:
            if x in chosen:
                removed.update(links[x])
                rec.add(x)
                moves[0] += 1
        else:
            z = max(sorted(v), key=lambda y: sum(y in e for e in triples))
            opposite = {e-{z} for e in triples if z in e}
            if len(opposite) < h*h:
                break
            removed = {z}
            if z in chosen:
                rec.add(z)
                aux.update(opposite)
                moves[1] += 1
        v -= removed
        aux = {e for e in aux if e <= v}
        assert safe(chosen, aux)
    return frozenset(rec), v, moves


def check_group(r, y, f, edges, threshold):
    high = frozenset(x for x in r if sum({x,z} in edges for z in y) >= threshold)
    bank = r-high
    if any(3*len(b) >= len(y) and safe(bank | b, f) for b in subsets(y)):
        return 0
    cross = [e for e in f if e <= bank | y]
    used, packed = set(), []
    for e in cross:
        if not e & used:
            used.update(e & y)
            packed.append(e)
    assert 3*len(packed) > len(y)
    for a in subsets(r):
        if safe((r-a) | y, f):
            pay = {min(e & (a-high)) for e in packed}
            assert 3*threshold*len(pay) > len(y)
    used.clear()
    count = 0
    for e in packed:
        if not e & used:
            used.update(e)
            count += 1
    assert 6*threshold*count > len(y)
    return 1


def main():
    rng = Random(151)
    projections = pairs = triples = groups = gains = excesses = 0
    for trial in range(82):
        v = frozenset(range(8))
        edges = {frozenset(e) for e in combinations(v, 2) if rng.random() < .42}
        if trial == 80:
            # A triangle of outsiders each with a private leaf in the bank.
            v = frozenset(range(6))
            edges = {frozenset(e) for e in combinations(range(3, 6), 2)}
            edges.update(frozenset((i, i+3)) for i in range(3))
        if trial == 81:
            # Four bank vertices seeing four distinct diagonals of a pentagon.
            v = frozenset(range(9))
            edges = {frozenset((4+i, 4+(i+1)%5)) for i in range(5)}
            edges.update(frozenset((i, 4+(i+j)%5)) for i in range(4) for j in (0, 2))
        try:
            f = conflicts(v, edges)
        except AssertionError:
            continue
        r = max((a for a in subsets(v) if safe(a, f)), key=len)
        u = v-r
        for d in subsets(r):
            bank = r-d
            domain, lists = project(u, bank, f)
            assert all(2 <= len(e) <= 3 for e in lists)
            for y in subsets(u):
                feasible = safe(bank | y, f)
                assert feasible == (y <= domain and safe(y, lists))
                if not feasible:
                    continue
                projections += 1
                assert len(y) <= len(d)
                rec, tail, (p, t) = replay(domain, lists, y, 1, len(domain)//2)
                assert y <= rec | tail and rec <= y
                assert replay(domain, lists, rec, 1, len(domain)//2)[:2] == (rec, tail)
                pairs += p
                triples += t
        for y in subsets(u):
            if y and safe(y, f):
                groups += check_group(r, y, f, edges, 2)
        for b in [frozenset(), frozenset(sorted(u)[:1])]:
            w = u-b
            fw = conflicts(w, edges)
            for menu in subsets(w):
                # Check the cap test even if this menu is too small to gain order.
                copies = frozenset((x,i) for x in w for i in range(1+(x in menu)))
                blown = {frozenset((x,y)) for x,y in combinations(copies, 2)
                         if {x[0],y[0]} in edges}
                fb = conflicts(copies, blown)
                # Every fibre subset with the same support has identical safety.
                expected = {frozenset(z) for e in fw for z in combinations(copies, len(e))
                            if {x[0] for x in z} == e}
                assert fb == expected
                t = max((a for a in subsets(w) if safe(a, fw)),
                        key=lambda a: len(a)+len(a & menu))
                y = t & menu
                if len(t)+len(y) <= len(r):
                    gains += len(copies) > len(v)
                    continue
                excesses += 1
                price = min(len(d) for d in subsets(r) if safe((r-d) | y, f))
                assert price <= 3*len(y) or price-len(y)-len(r)+len(t) > len(y)
    assert min(projections, pairs, triples, groups, excesses, gains) > 0
    print("projections, pair and triple records, packings, excesses, gains:",
          projections, pairs, triples, groups, excesses, gains)


if __name__ == "__main__":
    main()
