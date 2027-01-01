"""Frozen-clique checks of SeededHelpers, standard library only."""
from collections import Counter
from random import Random
from record_splits import conflicts, e, pairs, safe, subsets
from recipient_swaps import blockers, extend
from local_price_transfer import price, union

rng = Random(742)
stats = Counter()


def check(r, banks, f, q, a, b, cutoff):
    full = union(banks)
    x = full-q
    ok = [y for y in subsets(x) if safe(y, f)]
    h = max([0]+[price(r, y, f)+len(extend(y, x-y, f))-len(r) for y in ok])
    drawn = {ij for w in f if w <= x for ij in pairs(w)
             if not any(ij <= t for t in banks)}
    adj = {i: union(ij for ij in drawn if i in ij)-{i} for i in x}

    def n(y):
        return union(adj[i] for i in y)

    p0 = frozenset(i for i in x if len(adj[i]) > a)
    p, z = p0, frozenset()
    budget = 0
    results = []
    for t in banks:
        bank = frozenset(i for i in t-q if len(adj[i]) <= cutoff)
        limit = len(r)+h-len(bank)
        budget += limit

        def opt(w):
            return extend(w, bank-w, f)

        w = charged = frozenset()
        credit = steps = 0
        while True:
            j = opt(w)
            assert credit <= price(r, charged, f)+len(w-charged)
            assert len(bank)+steps <= credit+len(j) <= len(r)+h
            assert steps <= limit and len(w) <= b*steps
            assert len(j) >= len(bank)-a*b*steps
            choices = [y for y in ok if 0 < len(y) <= b and not y & p]
            rng.shuffle(choices)
            for y in choices:
                assert safe(w | y, f)
                loss = len(j)-len(opt(w | y))
                assert 0 <= loss <= a*len(y)
                rem = r-q-z
                u = max(subsets(y), key=lambda s: price(rem, s, f)-len(s))
                if loss < len(y):
                    u = frozenset()
                    cost = 0
                    stats['size steps'] += 1
                elif price(rem, u, f)+len(y-u) > loss:
                    cost = loss+1-len(y-u)
                    cert = next(s for s in subsets(rem) if price(s, u, f) >= cost)
                    assert len(cert) <= 2*cost
                    z |= cert
                    stats['certificate steps'] += 1
                else:
                    continue
                credit += cost+len(y-u)
                charged |= u
                w |= y
                p |= y | n(y)
                steps += 1
                break
            else:
                results.append((bank, w))
                break
    assert len(p-p0) <= b*(1+a)*budget and len(z) <= 2*(a*b+1)*budget
    rem = r-q-z
    for bank, w in results:
        j = extend(w, bank-w, f)
        tight = []
        for y in ok:
            if not y or y & p or len(y) > b:
                continue
            loss = len(j)-len(extend(w | y, bank-w-y, f))
            l = j-extend(w | y, j-y, f)
            assert 0 <= len(l)-loss <= len(j & (y | n(y)) & n(w))
            stats['gap tests'] += 1
            for u in subsets(y):
                assert loss >= price(rem, u, f)+len(y-u)
                labels = [rng.choice(bs) for i in rem if (bs := blockers(i, u, f))]
                names = labels+[frozenset({i}) for i in y-u]
                for indices in subsets(range(len(names))):
                    v = union(names[i] for i in indices)
                    lv = l & (v | n(v))
                    assert len(lv) >= len(indices)
                    assert not (j-lv) & v and safe(w | (j-lv) | v, f)
                    stats['Hall tests'] += 1
                stats['mixed assignments'] += int(bool(labels and y-u))
            if y & j or 2*len(y) > b or len(l) != len(y):
                continue
            if all(not (y & (s | n(s)) or n(s) & j & n(y)) for s, _ in tight):
                tight.append((y, l))
        for ids in subsets(range(len(tight))):
            y = union(tight[i][0] for i in ids)
            l = union(tight[i][1] for i in ids)
            assert len(l) == len(y) and safe(w | (j-l) | y, f)
            stats['joint returns'] += int(len(ids) > 1)


def run():
    # Three pentagons. The two outside banks can exchange
    # corresponding vertices independently in either direction.
    v = frozenset(range(15))
    edges = {e(j+i, j+(i+1)%5) for j in (0, 5, 10) for i in range(5)}
    f = conflicts(v, edges)
    r = frozenset((0, 2, 5, 7, 10, 12))
    check(r, [frozenset((3, 8, 13)), frozenset((4, 9, 14))],
          f, frozenset(), 1, 4, 2)
    # A genuine first seed step, followed by a tight reoptimization
    # that cannot be performed inside the unique old optimum.
    s, x, p, q, m = range(5)
    r = frozenset(range(5, 10))
    bank = frozenset((p, q, m))
    edges = {e(i, i+5) for i in range(5)} | {e(s, 6), e(x, p), e(x, q)}
    edges |= set(pairs((s, p, m))) | set(pairs((s, q, m)))
    f = conflicts(frozenset(range(10)), edges)
    assert safe(r, f) and len(extend(frozenset(), frozenset(range(10)), f)) == 5
    assert price(r, {s}, f) == 2 and safe(bank, f)
    j = extend({s}, bank, f)
    assert j == {p, q} and not safe({s, p, m}, f) and not safe({s, q, m}, f)
    assert extend({s, x}, bank, f) == {m} and not extend({s, x}, j, f)
    assert not safe({x, p}, f) and not safe({x, q}, f)
    for _ in range(240):
        v = frozenset(range(10))
        edges = set()
        for ij in pairs(v):
            if rng.random() < .38 and not any(
                    set(pairs(ij | kl)) <= edges | {ij}
                    for kl in edges if not ij & kl):
                edges.add(ij)
        f = conflicts(v, edges)
        r = extend(frozenset(), v, f)
        out = list(v-r)
        rng.shuffle(out)
        banks = []
        for i in out:
            for j, t in enumerate(banks):
                if rng.randrange(2) and safe(t | {i}, f):
                    banks[j] |= {i}
                    break
            else:
                banks.append(frozenset({i}))
        for a in (1, 3):
            q = frozenset(i for i in v if rng.random() < .03)
            check(r, banks, f, q, a, 4, a+1)
    print(dict(stats))
    assert all(stats[s] for s in ('size steps', 'certificate steps',
                                  'mixed assignments', 'joint returns'))


if __name__ == '__main__':
    run()
