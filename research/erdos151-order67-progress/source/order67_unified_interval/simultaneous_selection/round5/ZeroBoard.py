"""Exact crossing sign search at c=0. See ZeroBoard.md."""
from functools import cache
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'transition'))
from SmallCut import transpose, indices, block, boards, edges, exterior, triangles, common

if not __debug__:
    raise RuntimeError("Enable assertions")


NO_AA = {5: 3, 6: 3, 7: 4, 8: 5, 9: 6}
TWO_AA = {3: (1, 1, -1), 4: (2, 2, 0), 5: (3, 3, 0),
          6: (4, 3, 2), 7: (4, 4, 2)}


def fails(i, d, p, q):
    """Only for c=0, d=c0, i=(e0-e)//2, p=plusAA and q=plusAO."""
    assert 0 <= p <= i and 0 <= q <= d
    if i == 0 and d in NO_AA:
        return q > NO_AA[d]
    if i == 2 and d in TWO_AA:
        return q > TWO_AA[d][p]
    return False


@cache
def opposite(n, cut):
    return tuple(sorted((k for k in range(1 << n)
                         if all((k >> x ^ k >> y) & 1 for x, y in cut)),
                        key=int.bit_count))


def systems(T, patterns, changed, test_triangles):
    # Enlarge the retained chords without losing the given row partition.
    out = set()
    for candidate in patterns:
        if not test_triangles:
            out.add(candidate)
            continue
        chords = tuple(sorted(candidate | changed))
        drops = {frozenset()}
        for tri in triangles(chords):
            if common(T, chords, tri):
                drop = {chords[t] for t in tri} - changed
                drops = {s | {e} for s in drops for e in drop}
        out.update(candidate - drop for drop in drops)
    return out


def cases(B, n, i):
    T = transpose(B)
    P = [(x, a) for x, row in enumerate(B) for a in indices(row)]
    assert len(P) == n
    first = sum(1 << j for j, (x, _) in enumerate(P) if not j or P[j-1][0] != x)
    for Y in exterior(B, False):
        groups = [tuple((P.index((x, a)), P.index((y, a))) for a in indices(B[x] & B[y]))
                  for x, y in Y]
        allowed = {}
        for a, b in edges(T):
            rows = T[a] & T[b]
            if any(rows >> x & rows >> y & 1 for x, y in Y):
                continue
            allowed[a, b] = tuple((P.index((x, a)), P.index((x, b))) for x in indices(rows))

        @cache
        def ok(k):
            # Bit l is one iff exterior chord signing l permits crossings k.
            bits = (1 << (1 << len(Y))) - 1
            for j, g in enumerate(groups):
                for x, y in g:
                    if not (k >> x ^ k >> y) & 1:
                        bits &= ~block(len(Y), j, k >> x & 1)
            return bits

        partitions = {frozenset(e for e, pairs in allowed.items()
                                if all((k >> x ^ k >> y) & 1 for x, y in pairs))
                      for k in range(1 << n) if not k & first}
        for w in range(i + 1):
            for J in combinations(allowed, w):
                changed = frozenset(J)
                parts = {s - changed for s in partitions}
                for kept in systems(T, parts, changed, n <= 5 and i == 2):
                    cut = sum((allowed[e] for e in sorted(kept)), ())
                    if not i:
                        if opposite(n, cut + sum(groups, ())):
                            # Both sides of a bipartition work for any OO signs.
                            continue
                        seen = 0
                        for k in opposite(n, cut):
                            if ok(k) & ~seen:
                                yield 0, k.bit_count()
                                seen |= ok(k)
                        continue
                    # If no AAA triangle meets either edit both appear on the
                    # board. Otherwise require exactly one positive AA edit.
                    for tied in ((True, False) if w == 2 else (True,)):
                        costs = {}
                        for k in opposite(n, cut):
                            for h in range(1 << w):
                                if tied and w == 2 and h.bit_count() != 1:
                                    continue
                                if any((h >> j & 1) == (k >> x & 1) == (k >> y & 1)
                                       for j, e in enumerate(J) for x, y in allowed[e]):
                                    continue
                                key = (1 if tied else h.bit_count(), k.bit_count())
                                costs[key] = costs.get(key, 0) | ok(k)
                        seen = 0
                        # Keep ties at each exterior signing's minimum cost.
                        for price in range(n + 3):
                            layer = 0
                            for (p, q), bits in costs.items():
                                if p + q == price:
                                    if bits & ~seen:
                                        yield p, q
                                    layer |= bits
                            seen |= layer


def main():
    for i, caps in ((0, NO_AA), (2, TWO_AA)):
        for d, S in boards(max(caps), not i):
            if d not in caps:
                continue
            maxima = [d // 2] if not i else [-1, -1, -1]
            for B in sorted(S):
                for p, q in cases(B, d, i):
                    maxima[p] = max(maxima[p], q)
            assert (tuple(maxima) if i else maxima[0]) == caps[d], (i, d, maxima)
            print("ZeroBoard", i, d, len(S), maxima, flush=True)
    # Combine disconnected incidence components when i=0.
    total = [0]
    for n in range(1, 10):
        total.append(max(NO_AA.get(k, k // 2) + total[n-k] for k in range(1, n+1)))
        assert total[n] == NO_AA.get(n, n // 2)


if __name__ == '__main__':
    main()
