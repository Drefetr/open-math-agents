"""Finite checks for PacketRank. No rank or Ramsey table inputs."""
from collections import Counter
from itertools import combinations, product
from random import Random
from record_splits import conflicts, e, pairs, rank, safe, subsets
from recipient_swaps import extend

stats = Counter()
rng = Random(151)


def partitions(mask):
    if not mask:
        yield ()
        return
    first = mask & -mask
    for blocks in partitions(mask ^ first):
        yield (first,) + blocks
        for j, x in enumerate(blocks):
            yield blocks[:j] + (x | first,) + blocks[j+1:]


def rank_check(rows, p):
    rows = [w for w in rows if sum(w) > p]
    n = len(rows)
    limit = 2**n
    members = [[i for i in range(n) if a >> i & 1] for a in range(limit)]
    cost = [0]+[sum(map(max, zip(*(rows[i] for i in m))))-p for m in members[1:]]
    dual = min(sum(cost[a] for a in part) for part in partitions(limit-1))
    z = [0]*n

    def check(y):
        return all(sum(y[i] for i in m) <= cost[a] for a, m in enumerate(members))

    for i in rng.sample(range(n), n):
        z[i] += 1
        while check(z):
            z[i] += 1
        z[i] -= 1
    assert sum(z) == dual
    bounds = [range(cost[1 << i]+1) for i in range(n)]
    direct = max(sum(y) for y in product(*bounds) if check(y))
    assert dual == direct
    stats['rank comparisons'] += 1
    return rows, z


def graph_check():
    v = frozenset(range(9))
    edges = set()
    for ij in pairs(v):
        if rng.random() < .41 and not any(
                set(pairs(ij | kl)) <= edges | {ij} for kl in edges if not ij & kl):
            edges.add(ij)
    bad = conflicts(v, edges)
    c = rank(v, bad)
    labels = rng.choice([s for s in subsets(v) if len(s) >= 2 and safe(s, edges)])
    d = frozenset(i for i in v-labels if rng.random() < .25)
    q = rng.randint(1, 2)
    deficit = {a: c-len(a)-len(extend(a, v-a, bad)) for a in subsets(labels)}
    p = max(q*len(a)-t for a, t in deficit.items())
    menu = {}
    rows = [s for s in subsets(v-labels-d) if safe(s, bad)]
    for row in rng.sample(rows, min(4, len(rows))):
        inside = {ij for ij in edges if ij <= row}
        isolated = row-frozenset().union(*inside)
        weights = []
        for x in labels:
            bs = [f-{x} for f in bad if x in f and not f & (isolated | d)
                  and not any(ij <= f for ij in inside)]
            t = len(v)-rank(v, bs)
            weights.append(max(0, min(q, q+1-t)))
        menu[tuple(weights)] = row
        h = v-labels-d-row
        for old in subsets(v-d):
            if old & isolated or not safe(old, bad | inside):
                continue
            assert len(old) <= c+p-sum(weights)
            u, b = old-(h | labels), old & labels
            if not safe(u | labels, bad):
                continue
            before = extend(u | b, h, bad)
            after = extend(u | labels, h, bad)
            loss = len(before)-len(after)-len(labels-b)
            assert len(old) <= c-deficit[labels]+loss
            if len(old) >= c-len(d) and deficit[labels] > len(d):
                projected = {f & before for f in bad if f <= u | labels | before
                             and f & (labels-b)}
                assert frozenset() not in projected
                assert len(before)-rank(before, projected) >= len(labels-b)+deficit[labels]-len(d)
                stats['hard answers'] += 1
    types, counts = rank_check(list(menu), p)
    output = {ij for ij in edges if not ij & d}
    extra = set()
    for w, count in zip(types, counts):
        for _ in range(count):
            i = len(v)+len(extra)
            extra.add(i)
            output.update(e(x, i) for x in menu[w])
    vertices = (v-d) | extra
    assert rank(vertices, conflicts(vertices, output)) <= c
    stats['nonempty graph installations'] += bool(extra)
    stats['marked installations'] += bool(extra and edges-bad)


def leaf_check():
    # 0..2 zero, 3..5 one, 6..8 selectors, 9 representative.
    hard = {(i, 3+i) for i in range(3)}
    soft = set(combinations(range(6, 9), 2))
    for i in range(3):
        soft.update([(6+i, 3+i), (6+i, (i+1)%3)])
    soft.update(product(range(10), range(10, 14)))
    b = len(soft)
    assert b == 49
    # Check the two internal positions of every length-three path.
    for x, y in product(range(2), repeat=2):
        assert max(a+c for a, c in product(range(2), repeat=2)
                   if a+c <= 1 and a+x <= 1 and c+y <= 1) == 1-x*y
    score = Counter()
    for mask in range(1 << 14):
        selected = {i for i in range(14) if mask >> i & 1}
        lost = [ij for ij in hard if set(ij) <= selected]
        if len(lost) > 1:
            continue
        size = b+len(selected)-sum(i in selected and j in selected for i, j in soft)
        if lost:
            score[lost[0]] = max(score[lost[0]], size)
            continue
        key = ('root', 9 in selected)
        score[key] = max(score[key], size)
        for side in (set(range(3)), set(range(3, 6))):
            key = (min(side), tuple(sorted(side & selected)))
            score[key] = max(score[key], size)
        stats['leaf states'] += 1
    assert score['root', True] == b+5 and score['root', False] == b+4
    for i in (0, 3):
        assert score[i, ()] == b+4
        for j in range(i, i+3):
            assert score[i, (j,)] == b+5
    for ij in hard:
        assert score[ij] == b+6


def node(left, right):
    out = [-100, -100]
    for u, v, a, b, z, t, y, w in product(range(2), repeat=8):
        if max(u+a, a+b, b+v, u+y, v+w, max(z, t)+max(y, w)) > 1:
            continue
        out[z] = max(out[z], left[u]+right[v]+a+b+z+t+y+w-3)
    return tuple(out)


def tree_check():
    # Scores relative to neutral. A blocked leaf may still have
    # a representative in a neutral solution, so use upper bounds.
    for extra in (0, 1, 2):
        for side in (0, 1):
            args = [(0, extra), (0, 0)]
            out = node(args[side], args[1-side])
            assert max(out) == extra and out[0] == max(0, extra-1)
    assert node((0, 1), (0, 1)) == (0, 1)


def controls(g, q):
    m = 2*g
    length = 8*g*q+2*q+1
    last = lambda i: [i%2]*(2*q+1)
    codes = [[[int(i//2 != j) for j in range(g)]*(8*q)+last(i) for i in range(m)],
             [[(i & j).bit_count()%2 for j in range(m)]*(4*q)+last(i) for i in range(m)]]
    for number, code in enumerate(codes):
        assert all(len(w) == length for w in code)
        for i, j in combinations(range(m), 2):
            dist = sum(x != y for x, y in zip(code[i], code[j]))
            if number:
                assert 3*dist-2*q > q*(m-1)
            elif i//2 == j//2:
                assert dist == 2*q+1 and code[i][:8*g*q] == code[j][:8*g*q]
            else:
                assert dist >= 16*q
            stats['word pairs'] += 1
    assert g*q > 3*(2*q+1)
    for groups in range(1, g):
        assert groups*(24*q-2*q-1) > (2*q+1)*(2*groups+1)
    # Exact path and cycle ranks after fixing labels and site use.
    def local(n, cycle, blocked):
        edges = list(zip(range(n-1), range(1, n)))
        if cycle:
            edges.append((0, n-1))
        return max(sum(s) for s in product(range(2), repeat=n)
                   if not any(s[i] for i in blocked) and all(s[i]+s[j] < 2 for i,j in edges))
    assert local(5, True, {0}) == 2
    p = [local(4, False, {j for j in (0, 3) if mask >> j & 1})
         for mask in [0, 1, 8, 9]]
    assert p == [2, 2, 2, 1]
    d = length*53+3*(length-1)
    cap = d+1+2*m*(2*q+1)
    for k in range(m+1):
        for sites in (0, q*(m-1), q*m+1):
            # With any site in the second installation, all path
            # endpoints and all extra-cycle contacts are blocked.
            path = m*p[3] if sites else k*p[1+(2 if k > 1 else 0)]+(m-k)*p[2 if k else 0]
            order = k+sites+d+(k == 0)+2*m*q+path*(q+1)
            assert order <= cap
            if not sites:
                assert cap-order == (0 if k <= 1 else q*k+1)
        stats['label counts'] += 1


if __name__ == '__main__':
    for _ in range(150):
        rank_check([tuple(rng.randrange(3) for _ in range(3))
                    for _ in range(rng.randint(1, 5))], rng.randrange(1, 5))
    leaf_check()
    tree_check()
    for q in (1, 3, 8):
        controls(16, q)
    for _ in range(180):
        graph_check()
    print(dict(stats))
