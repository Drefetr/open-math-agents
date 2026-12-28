"""Local double-cycle test and fixed-centre rank checks. Python 3.10+."""
from itertools import permutations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from Private.centres import R, B, v, p, base, rim, mask
from glue import graph, simple_tf, vertices
from Folding.critical import independent


def edge(i, j):
    return min(i, j), max(i, j)


def cycles(space, own, other_centres):
    # All simple odd cycles up to rotation and reversal.
    for k in range(5, len(space) + 1, 2):
        for c in permutations(space, k):
            if c[0] != min(c) or c[1] > c[-1]:
                continue
            edges = {edge(i, j) for i, j in zip(c, c[1:] + c[:1])}
            if not any(set(e) <= own or set(e) <= other_centres for e in edges):
                yield edges, set(c) - own


def possible(n, pair, centres):
    colours = [e.copy() for e, _ in pair]
    needs = [(k, i) for k, (_, points) in enumerate(pair) for i in points]

    def add(pos):
        if pos == len(needs):
            return True
        k, i = needs[pos]
        for j in centres[k]:
            e = edge(i, j)
            if e in colours[k]:
                continue
            if e in colours[1-k]:
                return add(pos + 1)
            colours[1-k].add(e)
            if simple_tf(graph(n, colours[0] | colours[1])) and add(pos + 1):
                return True
            colours[1-k].remove(e)
        return False

    return (not colours[0] & colours[1]
            and simple_tf(graph(n, colours[0] | colours[1])) and add(0))


def small(n):
    count = 0
    full = set(range(n))
    for r in range(3, n//2 + 1):
        spokes = set(range(r)), set(range(r, n))
        for x, y in product(range(2, r), range(2, n-r)):
            centres = set(range(x)), set(range(r, r+y))
            lists = [list(cycles(full - centres[k], spokes[k], centres[1-k]))
                     for k in (0, 1)]
            for pair in product(*lists):
                count += 1
                assert not possible(n, pair, centres)
    print('Marked contacts, candidate cycle pairs', n, count)


def sharp():
    spokes = set(range(4)), set(range(4, 10))
    centres = {0, 1, 2}, {4, 5, 6}
    edges = ({(3, 8), (3, 4), (5, 8), (5, 7), (0, 6), (5, 9), (2, 6), (1, 6), (4, 7)},
             {(0, 7), (2, 4), (0, 3), (1, 8), (1, 7), (3, 9), (2, 5), (1, 9)})
    assert not edges[0] & edges[1] and simple_tf(graph(10, edges[0] | edges[1]))
    for k in (0, 1):
        assert not any(set(e) <= spokes[k] for e in edges[k])
        assert not any(set(e) <= centres[k] for e in edges[0] | edges[1])
        outside = set(range(10)) - centres[k]
        tested = 0
        for state in product(range(3), repeat=len(outside)):
            f = dict(zip(sorted(outside), state))
            tested += 1
            if all(f.get(i) or f.get(j) for i, j in edges[1-k]):
                assert any(f.get(i) and f[i] == f.get(j) for i, j in edges[k])
        print('Sign, local cover assignments ruled out', k, tested)


def rank():
    # The order-ten hosts of Private/centres.py, with all ambient tests repeated.
    counts = [0]*5
    P = mask(range(6, 10))
    for cols in product([-1, 0, 1], repeat=4):
        for pc in product([-1, 0, 1, 2], repeat=4):
            bare = {(v, p)} | {(p, i) for i, j in enumerate(pc, 6) if j == 2}
            sides = [bare | f | {e for e, j in zip(rim, cols) if j == k}
                     | {(p, i) for i, j in enumerate(pc, 6) if j == k}
                     for k, f in enumerate(base)]
            edges = sides[0] | sides[1]
            G = graph(10, edges)
            if any((e in bare) == bool(G[e[0]] & G[e[1]]) for e in edges):
                continue
            H = [graph(10, s) for s in sides]
            if not all(map(simple_tf, H)):
                continue
            assert all(independent(G, G[i] & G[j]) for i, j in edges)
            forbidden = [mask(e) for e in bare] + [
                mask((i, j, h)) for i, j in edges for h in vertices(G[i] & G[j]) if h > j]
            safe = [0]
            for i in range(10):
                tests = [f ^ (1 << i) for f in forbidden if f.bit_length() == i+1]
                safe += [s | (1 << i) for s in safe if all(s & t != t for t in tests)]
            b = max(map(int.bit_count, safe))-1
            counts[0] += 1
            for J, O in permutations(H):
                deck = [s << 6 for s in range(16) if independent(J, s << 6)]
                for a, mate in [*permutations(R), *permutations(B)]:
                    A, Z = J[a] & P, P & ~(J[a] | J[mate])
                    x, = vertices(A)
                    S = O[x] & O[a] & P
                    assert independent(G, S)
                    K = (1 << x) | S | J[x]
                    for I in deck:
                        d = b - I.bit_count()
                        if d == 0 or d == 1 and (not I & A or not I & J[mate]) or d == 2 and not I & ~Z:
                            assert I & K
                            counts[d+1] += 1
                            if d == 2 and not I & J[x]:
                                assert I & S
                                counts[4] += 1
    print('Hosts, top, near, lower, lower needing opposite witness', *counts)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    for n in range(6, 10):
        small(n)
    sharp()
    rank()
