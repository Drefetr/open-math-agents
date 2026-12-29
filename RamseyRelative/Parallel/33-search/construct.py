"""Build the all-eight example from the 60-label seed of 14-fourrows.

The two shuffles reproduce the sampled edges under CPython 3.12. The full
JSON, checked from scratch, defines the instance independently of this recipe.
"""
import argparse
import json
import random
from itertools import product
from pathlib import Path


GADGET = [166, 529, 337, 432, 1038, 1545, 1668, 73, 1548, 354, 368]
# On the eight pools of nine classes, entry [i][j] for j<i gives the
# nonzero differences (column of j) - (column of i) modulo nine.
SHIFTS = [
    [],
    [''],
    ['2458', '8'],
    ['237', '46', ''],
    ['', '78', '2567', '8'],
    ['34', '', '6', '3478', '2367'],
    ['27', '268', '', '136', '56', '1'],
    ['47', '12378', '167', '', '6', '2567', '7'],
]
# A proper colouring on the 140 prefix exterior labels, starting at 6.
COLUMNS = ('8850312522170664623808311326244428107546516184370757052885672406363201'
           '4418538612037175423160453477621130885487607325327550786864045041133760')


def build(seed):
    links = range(4)
    tops = [set(range(6, 60)) | {144, 145} for _ in range(2)]
    nears = [{v for u, v in seed['edges'] if u == 2+i and v >= 6} for i in links]
    edges = {tuple(e) for e in seed['edges']}

    def join(left, right):
        for u, v in product(left, right):
            edges.add((min(u, v), max(u, v)))

    for i in links:
        start = 60 + 11*i
        nears[i].update(range(start, start+11))
        for u, mask in enumerate(GADGET):
            join([start+u], [start+v for v in range(u) if mask >> v & 1])
        join([1], [start+2, start+5])
        join([i+2], [start])
        for j, points in [(i ^ 2, [3, 6]), (i ^ 3, [4, 7, 9])]:
            contacts = [start+v for v in points]
            join([j+2], contacts)
            nears[j].update(contacts)
        start = 104 + 10*i
        nears[i].update(range(start, start+10))
        join(range(start, start+5), range(start+5, start+10))
        for s in (0, 1):
            marked = [v for u, v, sign in seed['sign'] if u == 2+i and v >= 6 and sign == s]
            join(range(start+5*s, start+5*s+5), marked)
    join([144], [145])
    old = [set() for _ in range(146)]
    for u, v in edges:
        old[u].add(v)
        old[v].add(u)

    skeleton = [set() for _ in range(72)]
    classes = []
    cursor = 146
    for a in range(72):
        i, col = divmod(a, 9)
        short = i >= 4 and col < [5, 4, 5, 4][i % 4]
        size = 10 if short else 11
        classes.append(range(cursor, cursor+size))
        cursor += size
        for j, offsets in enumerate(SHIFTS[i]):
            for delta in map(int, offsets):
                b = 9*j + (col+delta) % 9
                skeleton[a].add(b)
                skeleton[b].add(a)
                join(classes[a], classes[b])

    # First plant edges in a common column. Then greedily add more bare
    # edges without changing any pair in a specified top or near phase.
    contacts = [set() for _ in classes]
    used = [set() for _ in old]
    pairs = []
    for v, col in enumerate(map(int, COLUMNS), 6):
        for i in links:
            if v in nears[i]:
                continue
            pools = [4+i]
            if v not in tops[i//2]:
                pools.append(i)
            for pool in pools:
                a = 9*pool+col
                contacts[a].add(v)
                used[v].add(a)
            for j in range(9):
                pairs.extend((v, 9*pool+j) for pool in pools)
    rng = random.Random(1)
    rng.shuffle(pairs)
    for v, a in pairs:
        if (used[v] & skeleton[a]) or (old[v] & contacts[a]):
            continue
        contacts[a].add(v)
        used[v].add(a)
    pairs = [(u, v) for v in range(60, 146) for u in range(6, v)
             if not any({u, v} <= phase for phase in tops+nears)]
    rng.shuffle(pairs)
    for u, v in pairs:
        if used[u] & used[v] or old[u] & old[v] or v in old[u]:
            continue
        old[u].add(v)
        old[v].add(u)
        edges.add((u, v))
    for a, group in enumerate(classes):
        join(group, contacts[a] | {2 + (a//9) % 4})
    return dict(n=cursor, cap=221, root=0, terminal=list(range(cursor)),
                edges=sorted(edges), sign=seed['sign'])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('base', type=Path, help='14-fourrows/base.json')
    args = parser.parse_args()
    print(json.dumps(build(json.loads(args.base.read_text())), separators=(',', ':')))
