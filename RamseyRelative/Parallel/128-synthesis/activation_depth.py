"""Finite tests for ActivationDepth. All safety checks use the original host."""
from collections import Counter
from random import Random
from itertools import combinations

from record_splits import e, pairs, safe, subsets, conflicts, rank

rng = Random(151)
stats = Counter()


def thin(p, entries, mandatory, rows, k):
    live = set(entries)
    levels = {}
    birth = {}
    for g in range(len(p), -1, -1):
        current = sorted(live-mandatory, key=lambda a: (a[0], sorted(a[1])))
        rng.shuffle(current)
        for token in current:
            trial = live-{token}
            if all(len(p-{i for i, b in trial if b <= s}) <= d+k
                   for s, d in rows if d <= g):
                live = trial
        levels[g] = live.copy()
        for token in live:
            birth[token] = g
    for (i, b), g in birth.items():
        if (i, b) in mandatory:
            continue
        for s, d in rows:
            if d != g or not b <= s:
                continue
            used = {(j, a) for j, a in levels[g] if a <= s}
            ans = p-{j for j, _ in used}
            if len(ans) != k+d or sum(j == i for j, _ in used) != 1:
                continue
            assert (i, b) in used
            paid = set()
            for j, a in entries:
                if j in ans and a <= s:
                    assert birth.get((j, a), len(p)+1) > g
                    if not paid & (a | {j}):
                        paid.update(a | {j})
            assert len(paid) >= k
            stats['private certificates'] += 1
            stats['positive depth'] += (g > 0)
            break
        else:
            raise AssertionError('missing exact-depth certificate')
    return birth


def spend(w, graph, bad, birth, mandatory):
    protected = {x: i for i, a in mandatory for x in a}
    records, removed = [], {}

    def reserve(points, owners):
        assert points and not any(points & r for r in records)
        for x in points:
            for i in owners[x]:
                if protected.get(x) != i:
                    removed[i, x] = len(records)
        records.append(points)

    while True:
        live = {(i, a) for i, a in birth if all((i, x) not in removed for x in a)}
        assert mandatory <= live
        owners = {x: {i for i, a in live if x in a} for x in w}
        shared = next((x for x in w if len(owners[x]) > 1), None)
        if shared is not None:
            reserve({shared}, owners)
            continue
        u = {x for x in w if owners[x]}
        singles = set().union(*(a for i, a in live if len(a) == 1))
        choices = [a for a in bad if a <= u]
        choices.extend(a for a in graph if a <= u and a & singles)
        if not choices:
            return live, records, removed
        f = rng.choice(choices)
        stats['protected evidence'] += bool(f & protected.keys())
        reserve(f-protected.keys(), owners)


def test(p, w, graph, k, protect):
    bad = conflicts(p | w, graph)
    c = rank(p | w, bad)
    rows = [(s, c-len(s)) for s in subsets(w) if safe(s, bad)]
    entries = {(next(iter(f & p)), f-p) for f in bad if f & p}
    mandatory = set()
    if protect:
        points = set()
        for i, a in sorted(entries, key=lambda x: (x[0], sorted(x[1]))):
            if not points & a and not any(e(x, y) in graph for x in a for y in points):
                points.update(a)
                mandatory.add((i, a))
    birth = thin(p, entries, mandatory, rows, k)
    live, records, removed = spend(w, graph, bad, birth, mandatory)
    for s, d in rows:
        tested = p-{i for i, a in live if a <= s}
        if len(tested) <= k+d:
            continue
        stats['active selections'] += 1
        stats['protected selections'] += bool(protect and mandatory)
        fresh = set(s)
        unused = tested.copy()
        used = set()
        for j in range((len(tested)-k-d+4)//5):
            g = c-len(fresh)
            assert g <= d+4*j and g <= len(p)
            eligible = [(i, a) for (i, a), b in birth.items()
                        if i in unused and a <= fresh and b <= g]
            i, a = rng.choice(eligible)
            assert (i, a) not in mandatory
            first = min(removed[i, x] for x in a if (i, x) in removed)
            r = records[first]
            assert a & r and not used & (a | r)
            used.update(a | r)
            unused.remove(i)
            cost = a | set().union(*(q for q in records if q & a))
            assert len(cost & fresh) <= 4
            fresh -= cost
            stats['multiple hits'] += j > 0


def continuation(p, w, graph, k, cutoff):
    bad = conflicts(p | w, graph)
    c = rank(p | w, bad)
    old = [(s, c-len(s)) for s in subsets(w) if safe(s, bad)]
    live = {(next(iter(f & p)), f-p) for f in bad if f & p}
    lists, certificates = [], []
    for h in range(k+1):
        rows = [(s, d) for s, d in old if d <= cutoff+k-h]
        for token in sorted(live, key=lambda q: (q[0], sorted(q[1]))):
            trial = live-{token}
            if all(len(p-{i for i, b in trial if b <= s}) <= d+h for s, d in rows):
                live = trial
        lists.append(live.copy())
        cert = {}
        for s, d in rows:
            seen = {(i, b) for i, b in live if b <= s}
            ans = p-{i for i, _ in seen}
            if len(ans) != d+h:
                continue
            options = []
            for j in range(1, h+1):
                used = set()
                pack = []
                all_cliques = []
                for i, b in lists[h-j]-live:
                    if i in ans and b <= s:
                        all_cliques.append(b | {i})
                    if i in ans and b <= s and not used & (b | {i}):
                        pack.append((i, b))
                        used.update(b | {i})
                assert 3*len(pack) >= j
                for veto in combinations(set().union(*all_cliques), j-1):
                    assert any(clique.isdisjoint(veto) for clique in all_cliques)
                stats['jump checks'] += 1
                if j == 1:
                    options = pack
            for i, b in seen:
                if sum(v == i for v, _ in seen) == 1:
                    cert[i, b] = options
        assert cert.keys() == live
        certificates.append(cert)
    for token in lists[k]:
        chain = [token]
        for h in range(k, 0, -1):
            nxt = certificates[h][chain[-1]][0]
            assert nxt[0] != chain[-1][0] and nxt not in chain
            chain.append(nxt)
        assert len(chain) == k+1
        stats['complete chains'] += 1


def templates():
    for trial in range(20):
        v = set(range(10))
        edges = set()
        for a, b in combinations(sorted(v), 2):
            if rng.random() < .35 and not any(e(x, a) in edges and e(x, b) in edges
                                               for x in v-{a,b}):
                edges.add(e(a, b))
        independent = [s for s in subsets(v) if s and safe(s, edges)]
        alpha = max(map(len, independent))
        def hood(s):
            return set().union(*(a for a in edges if a & s))-s
        left, chosen = v.copy(), set()
        slope = 5/alpha
        while True:
            small = next((s for s in independent if s <= left
                          and len(hood(s) & left) < slope*len(s)), None)
            if not small:
                break
            chosen.update(small)
            left -= small | hood(small)
        assert safe(chosen, edges) and len(v-left) <= 5+alpha
        for s in independent:
            if s <= left:
                assert len(hood(s) & left) >= slope*len(s)
                stats['expanded selections'] += 1


if __name__ == "__main__":
    templates()
    p, w = set(range(5)), set(range(5, 12))
    for _ in range(90):
        graph = set()
        for a, b in combinations(range(12), 2):
            if b in p or rng.random() >= .32:
                continue
            common = {x for x in p | w if x not in (a, b)
                      and e(x, a) in graph and e(x, b) in graph}
            if safe(common, graph):
                graph.add(e(a, b))
        for protect in (False, True):
            test(p, w, graph, 1, protect)
        continuation(p, w, graph, 2, 3)
    # The first pivot protects all shared contacts, forcing multiple hits.
    p, w = set(range(8)), set(range(8, 16))
    graph = {e(i, x) for i in p for x in w}
    test(p, w, graph, 1, True)
    continuation(p, w, graph, 4, 3)
    assert stats['complete chains'] and stats['jump checks']
    assert all(stats[key] for key in ('positive depth', 'protected selections',
                                      'protected evidence', 'multiple hits',
                                      'expanded selections'))
    print(dict(stats))
