"""Filter nine-links by mixed pair recolouring. See PairColour.md."""
from collections import defaultdict
from functools import cache
from itertools import permutations
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")
sys.path.insert(0, str(Path(__file__).resolve().parents[3] /
                "order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30"))
from TenPrice import allowed, blocked, bits, minimal

pc = int.bit_count


class Seed:
    def __init__(self, line):
        d, *tail = map(int, line.split())
        self.G = tuple(tail[:d])
        self.H, _, self.forced, paths = tail[d:d+4]
        self.light = ((1 << d) - 1) ^ self.H
        assert len(tail) == d + 4 + paths and d in (8, 9)
        self.touched = 0
        for x in bits(self.light):
            self.touched |= self.G[x] & self.H

    def labels(self, large):
        return sorted(1000*((self.H >> i & 1) + (large >> i & 1))
                      + 100*pc(g) + 10*pc(g & self.H) + pc(g & large)
                      for i, g in enumerate(self.G))

    def group(self, x, y):
        assert self.G[x] >> y & 1
        return tuple(self.H >> i & 1 for i in bits(self.G[x] ^ (1 << y)))


@cache
def projections(G, x, y):
    # All colourings outside two distinguished positions of one link.
    assert G[x] >> y & 1 and not G[x] & G[y]
    order = list(bits(G[x] ^ (1 << y))) + list(bits(G[y] ^ (1 << x)))
    k = len(order)
    order += sorted(set(range(len(G))) - set(order) - {x, y})
    n = len(order)
    assert n == len(G) - 2
    universe = (1 << (1 << n)) - 1
    ones = [sum(1 << j for j in range(1 << n) if j >> i & 1) for i in range(n)]
    possible = {universe}
    for i in range(n):
        for j in range(i):
            if G[order[j]] >> order[i] & 1:
                cond = ones[i] | ones[j], universe ^ (ones[i] & ones[j])
                possible = {m & p for m in possible for p in cond}
    for i in reversed(range(k, n)):
        possible = {(m | (m >> (1 << i))) & ((1 << (1 << i)) - 1)
                    for m in possible}
    return tuple(sorted(possible - {0}))


@cache
def orders(classes):
    return [p for p in permutations(range(len(classes)))
            if tuple(classes[i] for i in p) == tuple(sorted(classes))]


@cache
def rename(families, order):
    # Position j in the target comes from order[j] in the source.
    words = [1 << sum(1 << j for j, i in enumerate(order) if w >> i & 1)
             for w in range(1 << len(order))]
    return tuple(sum(words[w] for w in bits(m)) for m in families)


@cache
def pointed(families):
    # Preserve the full designated word, including the shared B coordinates.
    result = set()
    for s in range(max(families).bit_length()):
        result.update(minimal(f for f in families if f >> s & 1))
    return tuple(sorted(result))


def code(classes):
    return len(classes), sum(classes)


def pools(seeds, ids):
    left, right = defaultdict(set), defaultdict(set)
    for i in ids:
        r = seeds[i]
        for u in bits(r.H & ~r.forced):
            for w in bits(r.G[u] & ~r.forced):
                # u stands for v. The position w is the other deleted endpoint.
                if (r.H >> w & 1) != (len(r.G) == 8):
                    continue
                A, B = r.group(u, w), r.group(w, u)
                dst = left if len(r.G) == 8 else right
                entry = dst[code(A), code(B)]
                F = projections(r.G, u, w)
                for a in orders(A):
                    for b in orders(B):
                        perm = a + tuple(len(a) + j for j in b)
                        entry.update(rename(F, perm))
    return [{k: pointed(tuple(sorted(f))) for k, f in z.items()} for z in (left, right)]


@cache
def combine(a, b, c, left, right):
    # A pattern has bits for xy, xA, yC, in that order. For a fixed
    # left family, first tabulate every possible right B-string.
    masks = set()
    right_strings = [tuple((z >> c, (z % (1 << c)) << (a+1)) for z in bits(g))
                     for g in right]
    for f in left:
        choices = [0] * (1 << b)
        for x in bits(f):
            for t in range(1 << b):
                choices[t] |= allowed(x >> a, t, b) << (2 * (x % (1 << a)))
        for pairs in right_strings:
            mask = 0
            for t, shift in pairs:
                mask |= choices[t] << shift
            if mask:
                masks.add(mask)
    return tuple(sorted(masks))


@cache
def options(A, C):
    # Combine only when both endpoints agree on B.
    a, c = A[0], C[0]
    masks = set()
    for (a_key, B), F in LEFT.items():
        if a_key == A and (C, B) in RIGHT:
            masks.update(combine(a, B[0], c, F, RIGHT[C, B]))
    # Inverted index for retaining only options contained in each block.
    index = [bytearray((len(masks)+7)//8) for _ in range(2 << (a+c))]
    for i, m in enumerate(sorted(masks)):
        for t in bits(m):
            index[t][i//8] |= 1 << (i%8)
    return (1 << len(masks))-1, tuple(int.from_bytes(z, "little") for z in index)


@cache
def support(A, C, present):
    keep, index = options(A, C)
    for w in bits(((1 << len(index)) - 1) ^ present):
        keep &= ~index[w]
        if not keep:
            return 0
    return sum(1 << j for j in bits(present) if index[j] & keep)

@cache
def blocked_words(G):
    return blocked([set(bits(g)) for g in G])


@cache
def groups(G, H, x, y):
    edges, words = blocked_words(G)
    def group(u, w):
        return sorted(bits(G[u] ^ (1 << w)), key=lambda i: H >> i & 1)
    positions = [edges.index(tuple(sorted((x, y))))]
    positions += [edges.index(tuple(sorted((x, i)))) for i in group(x, y)]
    positions += [edges.index(tuple(sorted((y, i)))) for i in group(y, x)]
    mask = sum(1 << j for j in positions)
    blocks = defaultdict(list)
    for w in words:
        shift = sum(1 << k for k, j in enumerate(positions) if w >> j & 1)
        blocks[w & ~mask].append((w, 1 << shift))
    return tuple(blocks.values())


@cache
def required(r, large):
    # Only large positions incident with a light are relevant to this test.
    if len(r.G) == 8 or not r.light:
        return 0
    edges, words = blocked_words(r.G)
    keep = set(words)
    tests = []
    for x in bits(r.light):
        for y in bits(r.G[x] & r.H & ~large):
            tests.append((code(r.group(x, y)), code(r.group(y, x)),
                          groups(r.G, r.H, x, y)))
    while keep:
        old = len(keep)
        for A, C, blocks in tests:
            for block in blocks:
                present = sum(z for w, z in block if w in keep)
                if not present:
                    continue
                ok = support(A, C, present)
                if ok != present:
                    for w, z in block:
                        if not z & ok:
                            keep.discard(w)
        if len(keep) == old:
            break
    if not keep:
        return 2
    need = 0
    for j, (u, v) in enumerate(edges):
        for i, (s, t) in enumerate(edges[:j]):
            path = (1 << u) | (1 << v) | (1 << s) | (1 << t)
            lost = r.light & ~path
            if not lost or pc(path) != 3:
                continue
            if all(w & ((1 << i) | (1 << j)) for w in keep):
                need = 1
                if pc(lost) > 1 or r.G[lost.bit_length()-1] & r.H & ~(path | large):
                    return 2
    return need


def run(src, oriented, small_out, oriented_out):
    global LEFT, RIGHT
    seeds = [Seed(line) for line in open(src)]
    by_m = defaultdict(list)
    for line in open(oriented):
        m, i, f = map(int, line.split())
        if m in (113, 114, 115):
            r = seeds[i]
            assert not f & ~r.H and not r.forced & ~f
            by_m[m].append((i, f))
    with open(small_out, "w") as small, open(oriented_out, "w") as raw:
        for layers in ((113,), (114, 115)):
            ids = sorted({i for m in layers for i, f in by_m[m]})
            LEFT, RIGHT = pools(seeds, ids)
            options.cache_clear()
            support.cache_clear()
            required.cache_clear()
            for m in layers:
                unique = set()
                live = 0
                for i, f in by_m[m]:
                    r = seeds[i]
                    if required(r, f & r.touched) > int(m > 113):
                        continue
                    print(m, i, f, file=raw)
                    live += 1
                    unique.add((m, len(r.G), *r.labels(f)))
                assert (len(by_m[m]), live, len(unique)) == {
                    113: (70727, 54044, 15453),
                    114: (91385, 84330, 25845),
                    115: (92446, 85391, 26155),
                }[m]
                for row in sorted(unique):
                    if max(row[2:]) < 2000:
                        assert sum(x < 1000 for x in row[2:]) <= (1 if row[1] == 8 else 3)
                    print(*row, file=small)
                print(m, "orientations", len(by_m[m]), live, "signatures", len(unique),
                      flush=True)


if __name__ == "__main__":
    run(*sys.argv[1:])
