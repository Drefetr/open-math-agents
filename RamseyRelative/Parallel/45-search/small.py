"""Exhaust the unedited pair premise at cap 4. See Small.md."""
import argparse
import json
from collections import Counter, defaultdict
from itertools import combinations

from instance import load, require
from verify import witness


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def colours(g):
    deg = [x.bit_count() for x in g]
    return [(deg[v], tuple(sorted(deg[w] for w in bits(row))))
            for v, row in enumerate(g)]


def same(g, h, cg, ch):
    """Identify graphs only after finding an explicit adjacency-preserving bijection."""
    candidates = [tuple(j for j, y in enumerate(ch) if x == y) for x in cg]
    order = sorted(range(len(g)), key=lambda i: len(candidates[i]))
    image = []

    def extend():
        if len(image) == len(g):
            return True
        i = order[len(image)]
        for j in candidates[i]:
            if j in image:
                continue
            if all((g[i] >> u & 1) == (h[j] >> v & 1)
                   for u, v in zip(order, image)):
                image.append(j)
                if extend():
                    return True
                image.pop()
        return False

    return extend()


class Types:
    def __init__(self):
        self.buckets = defaultdict(list)
        self.reps = []

    def add(self, graph):
        col = colours(graph)
        bucket = self.buckets[tuple(sorted(col))]
        if not any(same(graph, h, col, ch) for h, ch in bucket):
            bucket.append((graph, col))
            self.reps.append(graph)


def extend(g):
    """All triangle-free cap-four one-vertex extensions of g."""
    n = len(g)
    independent = [0]
    for i, adj in enumerate(g):
        independent += [x | (1 << i) for x in independent if not adj & x]
    tops = [x for x in independent if x.bit_count() == 4]
    for row in independent:
        if all(t & row for t in tops):
            yield tuple(adj | (((row >> i) & 1) << n)
                        for i, adj in enumerate(g)) + (row,)


def remove(g, i):
    """Delete vertex i, closing up the bit positions."""
    low = (1 << i) - 1
    return tuple((x & low) | ((x >> 1) & ~low) for x in g[:i] + g[i+1:])


def universe():
    """For each n return all graphs admitting an unedited pair, up to relabelling."""
    graphs = [()]
    counts, eligible = [1], {}
    for m in range(1, 13):
        next_order = Types()
        for g in graphs:
            for h in extend(g):
                next_order.add(h)
        graphs = next_order.reps
        counts.append(len(graphs))
        if m >= 2:
            old = Types()
            for g in graphs:
                for i, j in combinations(range(m), 2):
                    old.add(remove(remove(g, j), i))
            eligible[m - 2] = old.reps
    return counts, eligible


def edges(g):
    return {(i, j) for i, j in combinations(range(len(g)), 2) if g[i] >> j & 1}


KINDS = ('0', 'E', 'I', 'EE', 'EI', 'II')


def generate(eligible):
    from search import search_side
    for n, graphs in eligible.items():
        for i, g in enumerate(graphs):
            side = {'n': n, 'cap': 4, 'edges': [list(e) for e in sorted(edges(g))]}
            result = search_side(side, None)
            for kind in KINDS:
                obj = result['free/' + kind]
                if type(obj) is dict:
                    yield [kind, obj]
                    break
            else:
                raise ValueError(f'missing positive witness at n={n} index={i}: {side}')


def replay(eligible, proofs):
    require(type(proofs) is list and len(proofs) == sum(map(len, eligible.values())),
            'wrong number of extensions')
    index = 0
    rows = 0
    for n, graphs in eligible.items():
        counts = Counter()
        for g in graphs:
            entry = proofs[index]
            index += 1
            require(type(entry) is list and len(entry) == 2 and entry[0] in KINDS,
                    'expected class and direct witness')
            kind, obj = entry
            _, _, available = witness(obj, n, 4, edges(g), 3, None, kind)
            rows += len(available)
            counts[kind] += 1
        print(n, len(graphs), *(counts[k] for k in KINDS))
    print('eligible rows across witnessed old graphs:', rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--emit', action='store_true', help='write proof list to stdout')
    mode.add_argument('--check', metavar='FILE', help='replay without importing search')
    args = parser.parse_args()
    counts, eligible = universe()
    proofs = load(args.check) if args.check is not None else list(generate(eligible))
    if args.emit:
        print(json.dumps(proofs, separators=(',', ':')))
        return
    print('triangle-free types at cap 4, orders 0..12:', *counts)
    print('pair deletions:', sum(m*(m-1)//2 * c for m, c in enumerate(counts)))
    print('n sides', *KINDS)
    replay(eligible, proofs)
    print('verified', len(proofs), 'positive witnesses')


if __name__ == '__main__':
    main()
