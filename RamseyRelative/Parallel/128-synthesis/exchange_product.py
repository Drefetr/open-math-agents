"""Checks for ExchangeProduct. Freeze all witnesses before any restart."""
from collections import Counter
from itertools import combinations
from random import Random
from record_splits import conflicts, e, pairs, rank, safe, subsets
from recipient_swaps import blockers, extend
from trigger_merges import union

rng = Random(151)
stats = Counter()


def check(t, r, bad, b, chosen=False):
    c, d = len(r), len(r)-len(t)
    assert rank(t | r, bad) == c and safe(t, bad) and safe(r, bad)
    # Only the small exterior T is enumerated in the planted examples.
    def complete(drop):
        if chosen:
            y = t-drop
            # Remove compulsory bare contacts before enumerating the rest.
            forbid = union(a & r for a in bad if a <= y | r and len(a & r) == 1)
            return extend(y, r-forbid, bad) if len(r-forbid) < 12 else None
        return extend(t-drop, r, bad)

    def solve(drop):
        y = t-drop
        a = complete(drop)
        if a is not None:
            return a
        # Branch only on a remaining forbidden clique.
        def best(s):
            w = next((w for w in bad if w <= y | s), None)
            return s if w is None else max((best(s-{x}) for x in w & s), key=len)
        return best(r-union(w & r for w in bad if len(w & r) == 1 and w <= y | r))

    full = {a: solve(a) for a in subsets(t)}
    h = max([0]+[len(a)-len(s) for a, s in full.items()])
    z, owners = set(), set()
    forced = 0
    while True:
        u = r-z
        bs = {x: blockers(x, t, bad) for x in u}
        free = {x for x in u if not bs[x]}

        def trig(g):
            return {x for x in u-free if all(w & g for w in bs[x])}

        res = {frozenset([i]): set() for i in sorted(t)}
        while True:
            opts = [(g, j, x) for g, j in combinations(res, 2)
                    if max(len(g), len(j)) < b for x in trig(g) & trig(j)]
            if not opts:
                break
            g, j, x = rng.choice(opts)
            assert x not in union(res.values())
            assert all(w <= g | j for w in bs[x])
            res[g | j] = res.pop(g) | res.pop(j) | {x}
            stats['merges'] += 1
        centres = {}
        for g, keep in res.items():
            assert len(keep) == len(g)-1 and keep <= trig(g)
            links = [w for i in g for w in blockers(i, u-keep, bad) if len(w) == 2]
            if chosen:
                links.sort(key=min, reverse=True)
            hit = next(((w, v) for w, v in combinations(links, 2) if not w & v), None)
            if hit:
                spend = keep | union(hit)
                assert len(spend) == len(g)+3 and not z & spend
                z.update(spend)
                owners.update(g)
                forced += len(g)+1
                assert forced <= c-len(full[t-owners]) <= len(owners)+d+h
                stats['restarts'] += 1
                stats['merged restarts'] += int(len(g) > 1)
                break
            if links:
                centres[g] = min(frozenset.intersection(*links))
        else:
            break
    assert len(z) <= 4*b*(d+h)
    assigned = {}
    deficient = []
    for g, keep in res.items():
        extra = trig(g)-keep if len(g) < b else set()
        assigned[g] = keep | ({min(extra)} if extra else set())
        if not extra and len(g) < b:
            deficient.append(g)
    name = {g: centres[g] for g in deficient if centres.get(g) in free}
    mult = Counter(name.values())
    records = []
    for x in u-free:
        w = bs[x][0]
        for g in deficient:
            if w & g and x not in trig(g):
                other = next(v for v in bs[x] if not v & g)
                records.extend(e(g, j) for j in deficient if other & j)
    assert len(records) <= 4*c
    for j in subsets(deficient):
        drop = union(j)
        a = full[drop]
        names = {name[g] for g in j if g in name}
        assert safe(t | ((a & free)-names), bad)
        assert len(j)-len(names & a) <= len(z)+d+h+sum(w <= j for w in records)
        stats['completion counts'] += 1
    w = {x for x in mult if mult[x] > 1}
    edges = {a & w: next(iter(a & t)) for a in bad if len(a & w) == 2 and a & t}
    assert rank(w, edges) <= d
    matched = set()
    tickets = {}
    covered = set()
    for ends, tip in edges.items():
        chosen_blocks = frozenset(next(g for g in name if name[g] == x and tip not in g)
                                  for x in ends)
        if chosen_blocks in records:
            covered.add(ends)
        elif not ends & matched:
            matched.update(ends)
            tickets[chosen_blocks] = tip
    stats['covered edges'] += len(covered)
    assert len(covered) <= len(records)
    assert all(v & matched or v in covered for v in edges)
    for sample in subsets(tickets):
        j = union(sample)
        drop = union(j)
        lost = sum(tickets[pair] in drop for pair in sample)
        a = full[drop]
        assert len(sample)-lost <= len(j)-len({name[g] for g in j} & a)
        assert all(v not in records for v in sample)
        stats['matched edges tested'] += len(sample)
        assert not lost
    for g, x in name.items():
        if mult[x] == 1:
            assigned[g].add(x)
    assert len(union(assigned.values())) == sum(map(len, assigned.values()))
    orig = {g: frozenset(sorted(g)[:len(v)]) for g, v in assigned.items()}
    live = {g for g in orig if orig[g]}
    arcs = {e(g, j) for g in live for j in live-{g} if centres.get(g) in assigned[j]}
    for changed in subsets(live):
        if any(v & changed and v-changed for v in arcs):
            continue
        assert safe(union(assigned[g] if g in changed else orig[g] for g in live), bad)
        stats['switch rows'] += 1


def controls():
    # Vertical reservations with two disjoint external pairs.
    t, r = frozenset(range(6)), frozenset(range(6, 16))
    edges = {e(i, i+6) for i in range(2, 6)}
    edges.update(e(i, 12+2*i+j) for i in (0, 1) for j in (0, 1))
    for tri in [(0, 1, 6), (0, 1, 7), (0, 8, 9), (1, 10, 11)]:
        edges.update(pairs(tri))
    check(t, r, conflicts(t | r, edges), 3)
    # The first two pairs at each source are private cleaning witnesses.
    # Two free names then have two blocks each, with tip 0 between them.
    t = frozenset(range(4))
    r = frozenset(range(4, 26))
    edges = set()
    for i in t:
        for j in (0, 2):
            edges.update(pairs((i, 10+4*i+j, 11+4*i+j)))
        edges.update(pairs((i, 4+i//2, 6+i)))
    edges.update(pairs((0, 4, 5)))
    check(t, r, conflicts(t | r, edges), 2, True)
    # A new entrant needs both of the chosen blocks to enter.
    r = r | {26}
    edges.update((e(1, 26), e(2, 26)))
    check(t, r, conflicts(t | r, edges), 2, True)


if __name__ == '__main__':
    controls()
    v = frozenset(range(10))
    for _ in range(180):
        edges = set()
        for a in pairs(v):
            if rng.random() < .45 and not any(all(b in edges | {a} for b in pairs(a | z))
                                               for z in pairs(v-a)):
                edges.add(a)
        bad = conflicts(v, edges)
        cap = rank(v, bad)
        r = rng.choice([x for x in subsets(v) if len(x) == cap and safe(x, bad)])
        t = extend(set(), v-r, bad)
        check(t, r, bad, rng.randrange(1, 5))
    assert stats['matched edges tested'] and stats['merged restarts']
    assert stats['covered edges']
    print(dict(stats))
