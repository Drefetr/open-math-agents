"""Independent checks for 102. Standard library only, run with assertions."""
from functools import cache
from hashlib import sha1
from itertools import combinations, product
from pathlib import Path
import sys


def edge(x, y):
    assert x != y
    return frozenset((x, y))


def graph6(path):
    # The file identity is the one in 94/Sources.json, at the 84 pin.
    raw = Path(path).read_bytes().replace(b'\r\n', b'\n')
    assert sha1(b"blob %d\0" % len(raw) + raw).hexdigest() == (
        '2eb0ec93a32aab99605572900d5329505746157f')
    data = raw.strip()
    assert data[0] == 52 + 63 and len(data) == 222
    bits = iter(''.join(format(c - 63, '06b') for c in data[1:]))
    return {edge(i, j) for j in range(52) for i in range(j) if next(bits) == '1'}


def shifts(n, steps, offset=0):
    return {edge(offset+i, offset+(i+d) % n) for i in range(n) for d in steps}


def independent(n, edges):
    # Branch on the first half. Cache an exact independent-set polynomial
    # (represented only by its highest degree and leading coefficient)
    # on every remaining subset of the second half.
    row = [0]*n
    for i, j in edges:
        row[i] |= 1 << j
        row[j] |= 1 << i
    assert all(not row[i] & row[j] for i, j in edges)
    assert all(0 <= x < (1 << n) and not x >> i & 1 for i, x in enumerate(row))

    def better(a, b):
        if a[0] == b[0]:
            return a[0], a[1] + b[1]
        return max(a, b)

    @cache
    def right(mask):
        if not mask:
            return 0, 1
        u = mask.bit_length()-1
        rest = mask ^ (1 << u)
        degree, count = right(rest & ~row[u])
        return better(right(rest), (degree+1, count))

    def left(mask, available):
        if not mask:
            return right(available)
        u = mask.bit_length()-1
        rest = mask ^ (1 << u)
        degree, count = left(rest & ~row[u], available & ~row[u])
        return better(left(rest, available), (degree+1, count))

    # Interleave the two layers at order 58.
    a = sum(1 << u for u in range(0, n, 2))
    result = left(a, ((1 << n)-1) ^ a)
    right.cache_clear()
    return result


def seeds(file):
    g58 = (shifts(29, (4, 6, 7, 9)) | shifts(29, (4, 6, 13, 14), 29) |
           {edge(i, 29+(i+d) % 29) for i in range(29) for d in (0, 2, 3, 5)})
    lo = {1: 2}
    for n, g, rank, count in [
        (35, shifts(35, (8, 12, 14, 17)), 8, 3360),
        (45, shifts(45, (1, 3, 5, 12, 19)), 10, 1539),
        (52, graph6(file), 11, 11303),
        (58, g58, 12, 32625),
        (63, shifts(63, (1, 3, 9, 15, 20, 22)), 13, 20790),
    ]:
        a, t = independent(n, g)
        assert (a, t) == (rank, count)
        print('order, edges, alpha, maxima:', n, len(g), a, t)
        lo[a] = n
    for n in range(14, 32):
        lo[n] = max(lo[i]+lo[n-i]+i+1 for i in range(1, n//2+1)
                    if i in lo and n-i in lo)
    assert all(lo[n]+19 >= 6*n for n in range(12, 32))
    assert lo[16]+17 >= 96
    print('floors:', *(lo[n] for n in range(12, 32)))


def subsets(items):
    items = tuple(items)
    for k in range(len(items)+1):
        for s in combinations(items, k):
            yield set(s)


def cycle(seq):
    return {edge(u, v) for u, v in zip(seq, seq[1:]+seq[:1])}


def repair():
    # Old row union only. One representative for each kind of isolate.
    # x has been deleted. Use u for the retained contact y.
    cases = 0
    for mate, other, weak, orientation in product(range(1, 5), range(1, 5),
                                                  range(2), range(2)):
        p = '1234'
        j = 'u6789'
        if not orientation:
            i, k = '2i', '3i'
        else:
            i, k = '3i', '2i'
        ei, ej = {'i'}, {'j'}
        if weak:
            (ei if i == '2i' else ej).add('5')
        path = cycle('x'+p) - {edge('x', '1'), edge('x', '4')}
        rim = cycle(j)
        old = path | rim | {edge(*e) for e in ('cu', 'ud', 'de')}
        # Q contains the shore c,d of the surviving link c,u,d,e.
        P = set(p[(mate-1) % 2::2]) | ei
        J = set(j) | ej
        Q = set('cdg')
        S = set('0b')
        assert p[mate-1] in P and all(len(e & P) == 1 for e in path)
        assert j[other] in J and all(e <= J for e in rim)
        assert all(len(set(e) & Q) == 1 for e in ('cu', 'ud', 'de'))
        sites = dict(S=S, A=P, B=J, Z=Q, D=P | J)
        links = {edge(*e) for e in ('BS', 'BA', 'BZ', 'DS', 'DZ')}
        spokes = {edge(v, a) for v, row in sites.items() for a in row}
        graph = old | links | spokes
        verts = set().union(*graph)
        triangles = []
        for a, b in graph:
            common = {w for w in verts - {a, b}
                      if edge(a, w) in graph and edge(b, w) in graph}
            assert all(edge(u, v) not in graph for u, v in combinations(common, 2))
            triangles.extend({a, b, w} for w in common)
        marked = {e for e in graph if any(e <= tri for tri in triangles)}
        assert not links & marked
        assert marked & old == rim
        assert marked & spokes == {edge(v, a) for v in 'BD' for a in j}
        # Compare each original obstruction with the constraints on a
        # fixed selection of sites. All potential one- and two-point
        # conflicts are tested, even when the old pair itself was bare.
        link = {
            'S': {edge('0', w) for w in [p[mate-1], j[other], '5']},
            'Z': {edge(*e) for e in ('cu', 'ud', 'de')},
            i: path, k: rim,
        }
        singles = {'S': {'b'}, 'Z': {'g'}, i: {'i'}, k: {'j'}}
        for use in subsets(sites):
            if any(e <= use for e in links):
                continue
            # Check the three allowed families by the actual site graph.
            if use <= set('SAZ'):
                assert all(edge(v, a) not in marked for v in use for a in sites[v])
                want = {i if v == 'A' else v for v in use}
            else:
                assert use <= set('BD') or use <= set('AD')
                want = {k} if use == {'B'} else {i} if use == {'D'} else {i, k}
                assert len(use) == len(want)
                if i in want:
                    assert use & set('AD')
                if k in want:
                    assert use & set('BD')
            forbidden = {a for v in use for a in sites[v] if edge(v, a) not in marked}
            for label in want:
                assert singles[label] <= forbidden
                for pair in link[label]:
                    assert pair & forbidden or any(pair | {v} in triangles for v in use)
            if 'S' in want and i in want:
                assert p[mate-1] in forbidden
                if i == '2i' and weak:
                    assert '5' in forbidden
            # x is absent, so i,z have no old common point. The forbidden
            # simultaneous returns s,i,j and z,i,j never occur.
            assert not ({'S', i, k} <= want or {'Z', i, k} <= want)
            assert not {'Z', k} <= want
        cases += 1
    print('repair checks:', cases)


def equality():
    # Independent check of the mixed-point argument for rep=11.
    # Positions 0,1 are q,r, position 2 is the mate. Only incidences
    # of these three points matter. A singleton may project to nothing.
    small = [set(), {0}, {1}, {2}]
    full = {0, 1, 2}
    need = {(0, 0), (0, 1), (1, 0), (1, 1), (2, 2)}

    def covers(rows):
        return need <= set().union(*(set(product(a, b)) for a, b in rows))

    # In the 4+4 case rows of either full point may be nonmixed.
    for left, right in product(small, repeat=2):
        rows = [(full, left), (right, full)]
        extra = 3 - bool(left) - bool(right)
        # Nonmixed rows with a singleton outside the three positions are
        # charged as absent. This can only grant extra singleton pairs.
        assert len(need - set().union(*(set(product(a, b)) for a, b in rows))) > extra
    # In the 4+5 case a nonmixed full point would leave just two
    # singleton first projections, unable to cover three first positions.
    solutions = []
    for a, b, d in product(subsets(full), small, subsets(full)):
        if len(a) <= 2 and covers([(full, a), (b, d)]):
            assert a == {0, 1} and b == {2} and 2 in d
            solutions.append((a, b, d))
    assert solutions
    print('tight mixed projections:', len(solutions))


if __name__ == '__main__':
    assert __debug__
    repair()
    equality()
    if len(sys.argv) == 2:
        seeds(sys.argv[1])
    elif len(sys.argv) != 1:
        raise SystemExit('usage: python3 -B check.py [path/to/kolodyazhny52.g6]')
