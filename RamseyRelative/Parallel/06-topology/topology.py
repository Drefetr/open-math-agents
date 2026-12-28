"""Seven-site enumeration. Python 3.10+, standard library, assertions on."""
from collections import Counter
from itertools import combinations, permutations

V = "0123456"


def subsets(v, k):
    return (''.join(s) for s in combinations(v, k))


def free(edges, s):
    return all(e not in edges for e in subsets(sorted(s), 2))


def independent(edges, v, k):
    return [s for s in subsets(v, k) if free(edges, s)]


def minimal_hits(family, v):
    ans = []
    for k in range(len(v) + 1):
        for s in subsets(v, k):
            if all(set(e).intersection(s) for e in family):
                if all(not set(t).issubset(s) for t in ans):
                    ans.append(s)
    return ans


def graphs(prefix=()):
    """Adjoin vertices in order. Each entry lists earlier neighbours."""
    j = len(prefix)
    if j == len(V):
        yield tuple(sorted(i + V[h] for h, row in enumerate(prefix) for i in row))
        return
    for k in range(min(j, 3) + 1):
        for row in subsets(V[:j], k):
            if any(i in prefix[int(h)] for i, h in combinations(row, 2)):
                continue  # a new triangle
            other = sorted(set(V[:j]) - set(row))
            if any(all(i not in prefix[int(h)] for i, h in combinations(t, 2))
                   for t in subsets(other, 3)):
                continue  # a new independent four
            yield from graphs(prefix + (row,))


def image(edges, p):
    return tuple(sorted(''.join(sorted((p[int(i)], p[int(j)]))) for i, j in edges))


def catalogue():
    labelled = set(graphs())
    reps = []
    while labelled:
        seed = min(labelled)
        orbit = {image(seed, p) for p in permutations(V)}
        assert orbit <= labelled
        labelled -= orbit
        assert independent(seed, V, 3) and not independent(seed, V, 4)
        assert all(any(pair not in seed for pair in subsets(t, 2)) for t in subsets(V, 3))
        reps.append((seed, len(orbit)))
    return sorted(reps, key=lambda rec: (len(rec[0]), rec[0]))


def frames(edges):
    """Return coordinates 123uvrs in the notation of the proof."""
    def adj(a, b):
        return ''.join(sorted(a+b)) in edges

    for p in permutations(V):
        i, j, k, u, v, r, s = p
        if not all(free(edges, a) for a in (i+j+k, u+v+r, u+v+s, r+j+k, s+i)):
            continue
        if not all((adj(r, s), adj(r, i), adj(s, j), adj(u, i), adj(v, k))):
            continue
        if (adj(u, j) or adj(u, k)) and (adj(u, j) or adj(v, j)):
            yield ''.join(p)


def check_reduction(reps):
    # Check the converse for every optional cross-edge choice.
    mandatory = ('03', '24', '05', '16', '56')
    optional = ('13', '23', '04', '14', '26')
    count = 0
    for k in range(6):
        for extra in combinations(optional, k):
            e = tuple(sorted(mandatory + extra))
            if not ('13' in e or ('23' in e and '14' in e)):
                continue
            assert next(frames(e)) == V
            assert not independent(e, V, 4)
            assert all(any(a not in e for a in subsets(t, 2)) for t in subsets(V, 3))
            count += 1
    print("frames", count, "valid labelled cross-edge choices")
    print("id  orbit  edges | frame | minimal near hits | independent near hits")
    sizes = Counter()
    for n, (e, mult) in enumerate(reps, 1):
        pairs = independent(e, V, 2)
        triples = independent(e, V, 3)
        top = minimal_hits(pairs, V)
        assert set(top) == {''.join(sorted(set(V) - set(a))) for a in e}
        near = minimal_hits(triples, V)
        good = [s for k in range(4) for s in independent(e, V, k)
                if any(set(nh) <= set(s) for nh in near)]
        outside = sorted(set(V) - set(''.join(good)))
        assert independent(e, outside, 2)
        if good:
            assert set.intersection(*map(set, good))
        sizes[len(V) - len(outside)] += mult
        print(n, mult, *e, '|', next(frames(e)), '|', *near, '|', ' '.join(good) or '-')
    print("classes", len(reps), "labelled", sum(sizes.values()),
          "union histogram", sorted(sizes.items()))


def check_boundary(reps):
    edges = tuple("03 05 14 15 25 26 36 46".split())
    (index,) = [i for i, (e, _) in enumerate(reps, 1)
                if any(image(edges, p) == e for p in permutations(V))]
    classes = dict(X='123', Y='024', Z='345', T='0')
    assert all(free(edges, s) for s in classes.values())
    ans = {k: [] for k in (3, 2, 1)}
    for j in range(5):
        for s in subsets('XYZT', j):
            rem = sorted(set(V) - set(''.join(classes[i] for i in s)))
            for k, masks in ans.items():
                if not independent(edges, rem, k + 1) and all(not set(t) <= set(s) for t in masks):
                    masks.append(s)
    assert ans == {3: [''], 2: ['X', 'Y', 'ZT'], 1: ['XYZ', 'XZT']}
    print("Boundary class", index, "16 masks", ans)
    old = 'xyzuvwt'
    direct = 'xy yz xv zv yt uv vw wt tu'.split()
    direct = [''.join(sorted(e)) for e in direct]
    assert independent(direct, old, 4) == ['xzuw']
    assert not independent(direct, old, 5)
    assert all(free(direct, ''.join(e.replace(i, '') for e in direct if i in e)) for i in old)
    print("direct graph independent four xzuw, degrees y v",
          *(sum(i in e for e in direct) for i in 'yv'))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("enable assertions")
    graphs7 = catalogue()
    check_reduction(graphs7)
    check_boundary(graphs7)
