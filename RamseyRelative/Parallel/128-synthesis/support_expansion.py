"""Small deterministic regressions for SupportExpansion. Standard library."""
from random import Random
from seed_payment import conflicts, subsets


def safe_sets(v, bad):
    return [s for s in subsets(v) if not any(b <= s for b in bad)]


def edge(x, y):
    return frozenset((x, y))


def small():
    rng = Random(151)
    count = successes = 0
    v = frozenset(range(8))
    pairs = [s for s in subsets(v) if len(s) == 2]
    for _ in range(320):
        edges = {e for e in pairs if rng.random() < .38}
        if any(all(e in edges for e in pairs if e <= s)
               for s in subsets(v) if len(s) == 4):
            continue
        original = conflicts(v, edges)
        rows = safe_sets(v, original)
        cap = max(map(len, rows))
        maxima = [s for s in rows if not any(s < r for r in rows)]
        z = frozenset(rng.sample(sorted(v), rng.randrange(1, 4)))
        rem = v - z
        bad = conflicts(rem, edges)
        bare = {e for e in bad if len(e) == 2}
        new = bare - original
        live = safe_sets(rem, bad)
        d = frozenset(rng.sample(sorted(rem), rng.randrange(1, 4)))
        bonus = rng.randrange(1, 4)

        def weight(s):
            return len(s) + bonus * len(s & d)

        direct = max(map(weight, live))
        bills = []
        for s in maxima:
            r = s - z
            lost = {e for e in new if e <= r}
            bill = min(weight(q) for q in subsets(r)
                       if all(q & e for e in lost))
            bills.append(weight(r) - bill)
        assert max(bills) == direct
        opt = max(live, key=lambda s: (weight(s), -len(s & d)))
        for part in subsets(opt & d):
            if not part:
                continue
            pool = set().union(*(e - part for e in bare if e & part))
            assert not pool & opt
            free = {x for x in pool if (opt - part) | {x} in live}
            for group in subsets(free):
                if not any(e <= group for e in edges):
                    assert weight(group) <= weight(part) - int(
                        len(group & d) < len(part))
        count += 1
        for layer in subsets(rem - d):
            if any(e <= layer for e in edges):
                continue
            for row in live:
                y = row & d
                if not y or row & layer:
                    continue
                t = row - y
                free = {l for l in layer if t | {l} in live}
                b = {l for l in layer if any(edge(l, j) in bare for j in y)}
                if len(b & free) + cap - len(t) - len(free) < weight(y):
                    break
            else:
                assert direct <= cap
                successes += 1
    assert count > 100 and successes
    return count, successes


def example():
    # Check every independent projection, optimizing L and P exactly.
    d = [i for i in range(32) if i.bit_count() % 2 == 0]
    layer = {i + 32 for i in d}
    z, p = 64, 65
    v = frozenset(d + list(layer) + [z, p])
    adj = {i: {j for j in d if (i ^ j).bit_count() == 4} for i in d}
    edges = {edge(i, j) for i in d for j in adj[i]}
    edges |= {edge(i, j + 32) for i in d for j in adj[i]}
    edges |= {edge(z, i) for i in d + [p]}
    bad = conflicts(v, edges)
    for row in (set(d) | {p}, layer | {z}):
        assert not any(e <= row for e in bad)
    # Translation by a four-set explicitly supplies the bare matching.
    assert all(edge(i, (i ^ 15) + 32) in bad for i in d)
    assert edge(z, p) in bad
    after = conflicts(v - {z}, edges)
    assert after == {e for e in edges if z not in e}
    best = alpha = 0
    for y in subsets(d):
        if any(adj[i] & y for i in y):
            continue
        n = set().union(*(adj[i] for i in y))
        assert 5 * len(n) >= 11 * len(y)
        best = max(best, 2 * len(y) + len(layer) - len(n) + 1)
        alpha = max(alpha, len(y))
    assert alpha == 5 and best == 17
    return len(v), len(v) - 1 + len(d), best


if __name__ == "__main__":
    print("weighted ranks and sufficient tests", small())
    print("original order, new order, cap", example())
