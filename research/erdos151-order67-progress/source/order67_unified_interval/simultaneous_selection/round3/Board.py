"""Check the caps in Edits.py. See README.md for the graph reduction."""
from functools import cache
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'transition'))
from SmallCut import transpose, indices, block, boards, edges, triangles, common
from Edits import CAP

if not __debug__:
    raise SystemExit("Enable assertions")


@cache
def opposite(n, pairs):
    return tuple(k for k in range(1 << n)
                 if all((k >> x ^ k >> y) & 1 for x, y in pairs))


def row_edges(B):
    # Exact choice of all OO chords with a common active neighbour.
    possible = edges(B)
    forbidden = [sum(1 << j for j in tri)
                 for tri in triangles(possible) if common(B, possible, tri)]
    for s in range(1, 1 << len(possible)):
        if not any(s & t == t for t in forbidden):
            yield tuple(possible[i] for i in indices(s))


def check(B, n, maxima):
    P = [(x, a) for x, row in enumerate(B) for a in indices(row)]
    assert len(P) == n
    T = transpose(B)
    # Masks that differ by complementing whole rows give the same partition.
    first = sum(1 << i for i, (x, a) in enumerate(P) if i == 0 or P[i-1][0] != x)
    partitions = [k for k in range(1 << n) if not k & first]
    count = 0
    for Y in row_edges(B):
        groups = [tuple((P.index((x, a)), P.index((y, a))) for a in indices(B[x] & B[y]))
                  for x, y in Y]
        allowed = {}
        for a, b in edges(T):
            rows = T[a] & T[b]
            if any(rows >> x & rows >> y & 1 for x, y in Y):
                continue  # An AA chord here would give a K4.
            allowed[a, b] = tuple((P.index((x, a)), P.index((x, b))) for x in indices(rows))

        @cache
        def ok(k):
            # Bit j means OO sign assignment j accepts crossing assignment k.
            bits = (1 << (1 << len(Y))) - 1
            for i, group in enumerate(groups):
                for x, y in group:
                    if not (k >> x ^ k >> y) & 1:
                        bits &= ~block(len(Y), i, k >> x & 1)
            return bits

        patterns = set()
        for k in partitions:
            cut = tuple((x, y) for pairs in allowed.values()
                        for x, y in pairs if (k >> x ^ k >> y) & 1)
            uncut = [tuple(x for x, y in pairs if not (k >> x ^ k >> y) & 1)
                     for pairs in allowed.values()]
            patterns.add((cut, tuple(t for t in uncut if t)))

        for cut, options in sorted(patterns):
            # Repeated options are distinct AA chords, even if their lists coincide.
            for z in range(min(len(options), 2) + 1):
                for J in combinations(options, z):
                    for h in range(1 << z):
                        good = [k for k in opposite(n, cut)
                                if all(all((k >> x ^ h >> u) & 1 for x in xx)
                                       for u, xx in enumerate(J))]
                        possible = 0
                        for k in good:
                            possible |= ok(k)
                        if not possible:
                            continue
                        for i in range(z, 3):
                            for p in range(h.bit_count(), i - z + h.bit_count() + 1):
                                # Use all AA edits as given or reverse all of them.
                                costs = [(p + k.bit_count(), k) for k in good]
                                costs += [(i - p + n - k.bit_count(), (1 << n) - 1 - k)
                                          for k in good]
                                left = possible
                                for cost, k in sorted(costs):
                                    left &= ~ok(k)
                                    if not left:
                                        break
                                assert not left
                                maxima[i] = max(maxima[i], cost)
                                count += 1
    return count


def main():
    for n, S in boards(7, True):
        if n < 5:
            continue
        maxima = [(n + i) // 2 for i in range(3)]  # No OO chord.
        count = sum(check(B, n, maxima) for B in sorted(S))
        assert tuple(maxima) == CAP[n], (n, maxima)
        print(n, len(S), count, maxima, flush=True)
    assert all(x + 1 <= y for x, y in zip(CAP[5], CAP[7]))


if __name__ == '__main__':
    main()
