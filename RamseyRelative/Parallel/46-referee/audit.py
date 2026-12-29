"""Independent finite checks. Uses neither generators nor solver state."""
from itertools import (combinations, combinations_with_replacement, permutations,
                       product)
import json
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("enable assertions")


def subsets(n):
    return [frozenset(r) for k in range(n+1) for r in combinations(range(n), k)]


def bits(s):
    return sum(1 << v for v in s)


def decode(m, n):
    assert 0 <= m < 1 << n
    return frozenset(v for v in range(n) if m >> v & 1)


def link():
    e = [(v, w) for tail in ((1, 2, 3, 4), (5, 6, 7, 8))
         for v, w in zip((0,)+tail, tail+(0,))]
    bad = []
    for word in product(range(2), repeat=10):
        misses = [0]*10
        for u in subsets9:
            violated = [j for j, (x,y) in enumerate(e) if (x in u) == (y in u) == word[j]]
            if not violated:
                break
            if len(violated) == 1:
                misses[violated[0]] += 1
        else:
            bad.append(''.join(map(str, word)))
            assert misses == [5]*10
    assert bad == ['0101010101', '1010101010']
    row = {2,4,6,8}
    assert all(not {x,y} <= row for x,y in e)
    traces = [s for s in subsets9 if s.isdisjoint(row) and any({x,y} <= s for x,y in e)]
    assert traces and all(0 in s for s in traces)
    print('double cycles: 1024 words, inconsistent', bad, 'single misses 5 each, traces', len(traces))


def switch(proof):
    # No modular-neighbour bit formulas from the generator or its checker.
    sets = subsets(13)
    edges = [frozenset((i,j)) for i,j in combinations(range(13), 2) if j-i in (1,5,8,12)]
    counts = {s: sum(e <= s for e in edges) for s in sets}
    nb = {x: {y for y in range(13) if {x,y} in edges} for x in range(13)}
    assert all(not counts[frozenset(a)] for a in nb.values())
    assert all(y in nb[x] or nb[x] & nb[y] for x,y in product(range(13), repeat=2))
    lists = [{7,9,11}, {6,8,10,12}]
    for j, target in enumerate(lists):
        assert counts[frozenset(target)] == 0
        assert {v for v in nb if v not in target and not nb[v] & target} == (set() if j else {0,5})
    assert max(len(s) for s in sets if not counts[s]) == 4
    tops = [s for s in sets if not counts[s] and len(s) == 4]
    assert sorted(map(bits, tops)) == sorted(proof['tops'])
    assert all({v for v in nb if not nb[v] & t} == t for t in tops)
    pure = [[t for t in tops if not t & f] for f in lists]
    assert not set(pure[0]) & set(pure[1])
    domains = pure+[[s for s in pure[0] if not s & {0,5}]]
    rows = {decode(m,13): ws for m,*ws in proof['rows']}
    assert len(rows) == len(proof['rows'])
    assert set(rows) == {s for s in sets if counts[s] <= 1}
    singleton = [0,0]
    for r, ws in rows.items():
        available = [[t for t in domain if not t & r] for domain in domains]
        assert len(ws) == 3
        for possible, w in zip(available, ws):
            assert (decode(w,13) in possible) if w else not possible
        assert available[0] or available[1]
        for i in (0,1):
            hits = len(r & lists[1-i])
            if hits == 0 or (hits == 1 and not counts[r]):
                assert available[i]
                singleton[i] += hits
        if not counts[r] and (not r & lists[1] or not available[1]):
            assert available[2]
    u = {1,4,7,8,10,11}
    assert [e for e in edges if e <= u] == [{7,8},{10,11}]
    assert all(t & u for group in pure for t in group)
    print('switch: masks', len(sets), 'proof rows', len(rows), 'singleton exceptions', singleton)


def boundary():
    old = list(combinations(range(7), 2))
    code = {(a,b): 1 << j for j,(a,b) in enumerate(old)}
    def clique_mask(points):
        return sum(code[e] for e in combinations(sorted(points), 2))
    triples = [clique_mask(s) for s in combinations(range(7), 3)]
    fives = [clique_mask(s) for s in combinations(range(7), 5)]
    cert = json.loads(Path(__file__).with_name('boundary.json').read_text())
    seen = set()
    exceptions = []
    for label, witness in cert.items():
        m = int(label)
        edge = [e for j,e in enumerate(old) if m >> j & 1]
        assert m not in seen and m < 1 << len(old)
        assert not any(m & t == t for t in triples)
        assert all(m & t for t in fives)
        for p in permutations(range(7)):
            seen.add(sum(code[min(p[x],p[y]), max(p[x],p[y])] for x,y in edge))
        if witness is None:
            exceptions.append(m)
            continue
        # Check the actual graph on ten labels, all triangles and all five-sets.
        assert len(witness) == 4 and witness[3] in range(8)
        result = set(edge)
        for j, r in enumerate(witness[:3]):
            result.update((x,7+j) for x in decode(r,7))
        result.update(e for i,e in enumerate(combinations(range(7,10),2)) if witness[3] >> i & 1)
        for s in combinations(range(10), 3):
            assert not all(e in result for e in combinations(s,2))
        for s in combinations(range(10), 5):
            assert any(e in result for e in combinations(s,2))
    # Exhaust all labelled old graphs rather than relying on the generator's pruning.
    count = sum(not any(m & t == t for t in triples) and all(m & t for t in fives)
                for m in range(1 << 21))
    assert len(seen) == count
    assert len(exceptions) == 2
    for m in exceptions:
        deg = sorted(sum(v in e for j,e in enumerate(old) if m >> j & 1) for v in range(7))
        assert deg in [[0]+[3]*6, [3]*4+[4]*3]
        # Negative certificate by exhaustion. Only illegal singletons are pruned.
        independent = [s for s in subsets(7) if not m & clique_mask(s)]
        legal = [r for r in independent if all(t & r for t in independent if len(t) == 4)]
        tests = 0
        for rows in combinations_with_replacement(legal, 3):
            for mask in range(7):  # 7 would be the triangle
                pairs = [e for i,e in enumerate(combinations(range(3), 2)) if mask >> i & 1]
                tests += 1
                if any(rows[i] & rows[j] for i,j in pairs):
                    continue
                assert any(len(s)+len(t) > 4 and not any(i in s and j in s for i,j in pairs)
                           and all(t.isdisjoint(rows[i]) for i in s)
                           for t in independent for s in new_sets)
        print('exception', m, 'legal rows', len(legal), 'triple/graph choices', tests)
    print('C=4 N=7: labelled', count, 'orbits', len(cert), 'positive', len(cert)-2)


subsets9 = subsets(9)
new_sets = subsets(3)


def predecessor(b, edges):
    """One private layer per direction. Direct counts over all class/target choices."""
    choices = [a for a in subsets(b) if all(not {v,w} <= a for v,w in edges)]
    k = max(map(len, choices))
    tops = [a for a in choices if len(a) == k]
    # One neutral target and one free label. Test all maps per direction separately, combine their scores.
    m = 2*b+2
    g = m-1
    labels = subsets(m)
    maps = list(product(*[[t for t in tops if v in t] for v in range(b)]))
    # U_i-only cases with the extra vertex. The other layer attains k.
    # Every auxiliary edge contributes 1 iff a private label on it is absent.
    hits = 0
    results = [0,0]
    for s in range(b):
        ends = {2*s, 2*s+1}
        def target(left, right):
            return (int(g-1 not in left | right) +
                    sum(not {2*v,2*v+1} <= left | right for v in range(b)))
        def score(left, right):
            return (len(left)+len(right)+target(left,right) +
                    int(g not in left | right)+int(not (left | right) & ends))
        # Nonempty projections containing unequal class labels must use the erased rectangle.
        # Generate the exact allowed second projections by intersection of non-neighbours.
        pairs = []
        for l in labels[1:]:
            allowed = set(range(m))
            for x in l:
                allowed &= ends if x in ends else {x}
            for size in range(1,len(allowed)+1):
                pairs.extend((l,frozenset(r)) for r in combinations(allowed,size))
        assert score(set(),set())+2*k <= m+k
        for l,r in pairs:
            assert score(l,r)+2*min(k,b-k) <= m+k
        possible = [(l, score(l,set())) for l in labels[1:]]
        # Tabulate the best class/target score for each set of blocked contacts.
        cache = {}
        def best_score(blocked):
            if blocked not in cache:
                cache[blocked] = max((value for l,value in possible if not l & blocked), default=-m)
            return cache[blocked]
        scores = []
        for cover in maps:
            anc = {s}
            while True:
                prev = anc.copy()
                anc.update(x for x,t in enumerate(cover) if t & prev)
                if anc == prev:
                    break
            # Direct maximisation, without using closure in choosing class labels.
            best = 0
            for a in choices:
                blocked = {j for j in range(g-1) if cover[j//2] & a}
                if tops[0] & a:
                    blocked.update((g-1,g))
                    if a == anc:
                        hits += 1
                best = max(best, len(a)+best_score(frozenset(blocked)))
            assert best == m+int(anc in choices)
            scores.append((best,anc))
        for (x,p),(y,q) in product(scores,repeat=2):
            ok = max(x,y) <= m
            assert ok == (p not in choices and q not in choices)
            results[ok] += 1
    assert hits > 0
    print('predecessors b,k', b,k, 'cover maps', len(maps), 'pairs by index fail/pass',
          *results, 'one-way failures meeting default', hits)


def insertion_debit():
    # In a layer, H is a full pattern with link, N is full without link,
    # P is a proper pattern. A missing extra adds one to the full-case loss.
    tested = 0
    for d in range(2,8):
        for state in product('HNP',repeat=d):
            for sources in subsets(d):
                loss = sum((1 if a == 'N' else 2 if a == 'P' else 0)
                           + int(a != 'P' and (j-1)%d in sources and state[j-1] == 'H')
                           for j,a in enumerate(state))
                assert loss >= len(sources)
                tested += 1
    print('cyclic insertion loss: states and source subsets', tested)


if __name__ == '__main__':
    link()
    switch(json.loads(Path(sys.argv[1]).read_text()))
    boundary()
    predecessor(4, [(0,1)])
    predecessor(5, [(i,(i+1)%5) for i in range(5)])
    insertion_debit()
