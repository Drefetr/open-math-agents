"""Independent pricing and cross-edge checks. See Saturation.md for the hypotheses."""
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import subprocess
import tempfile


if not __debug__:
    raise RuntimeError("enable assertions")

UNIT = 120
TYPES = [(d, b) for d in range(8, 13) for b in range(4) if d >= 8 + b]
# integration/round3/Private.md. In particular the order-16 bound here is 40.
CAPS = {8: (17, [21]), 9: (13, [18, 26, 30]), 10: (8, [24, 30, 33, 35]),
        11: (5, [22, 26]), 12: (2, []), 13: (0, [])}


@cache
def floor(d, extra=0, private=0):
    top, limits = CAPS[d]
    best = 10**6
    for q in range(43):
        z = 42 - q + extra
        if z <= top:
            cap = limits[top-z] if top-z < len(limits) else d * min(5, 14-d)
            for singles in range(min(q, cap-private)+1):
                best = min(best, 3*q-singles)
    assert best < 10**6
    return best


def price(d, b):
    return UNIT * (30, 60, 60, 45, -200)[d-8] - 51*b*(UNIT//(13-d))


def fee(d, b):
    return (0, 27, 120, 180)[b] * (UNIT//(2*(13-d)))


def basics():
    assert [floor(d) for d in range(8, 14)] == [52, 63, 75, 84, 96, 113]
    assert floor(8, 2) == 56
    for d, b in TYPES:
        assert UNIT % (2*(13-d)) == 0
        p, f = price(d, b), fee(d, b)
        for slack in range(14-d):
            assert ((13-d-slack)*(60*d*UNIT-p)
                    <= UNIT*(690+30*floor(d)-660*(d-8)+51*b-450*slack))
        assert p+f <= 60*UNIT
        assert 30*d*UNIT-p >= 210*UNIT
        assert 30*d*UNIT-p-f >= 210*UNIT-11*b*UNIT//2
        assert 6*d*UNIT-p >= -6*UNIT
        assert 18*d*UNIT-p-f >= 102*UNIT
        assert (d, b) == (9, 0) or 18*d*UNIT-p-f > 105*UNIT

    # k>=4, and the tails omitted from the two- and three-contact check
    for k in range(4, 14):
        assert 210*k-690 >= 78+72*(k-3)
        assert 2*(210*k-690-78) > 3*11+k*5+2*3
    assert 2*(30*9+60-3*60-78) >= 3*5


@cache
def intersections(ds):
    """Use pair codegrees as coordinates, and solve for the triple interval."""
    out = []
    pairs = list(combinations(range(len(ds)), 2))
    for h in product(range(9), repeat=len(pairs)):
        loss = sum(h)
        if loss >= 9:
            continue
        if len(ds) == 2:
            if loss <= min(ds) and sum(ds)-loss <= 23:
                out.append((h, 0))
            continue
        # A given i belongs to (sum incident codegrees - triple) repeated hits.
        lower = max([0] + [sum(x for edge, x in zip(pairs, h) if i in edge)-d
                           for i, d in enumerate(ds)])
        upper = min(min(h), 22-sum(ds)+loss)
        out.extend((h, t) for t in range(lower, upper+1))
    return out


@cache
def payment(d, free, can_grow, private):
    """An unscaled gain in score units. Enlarge by highest degrees first."""
    best = floor(d, free)
    if d in (9, 10) and private:
        best = max(best, floor(d, private=1))
    for n in range(1, min(len(can_grow), 13-d)+1):
        best = max(best, floor(d+n)-2*sum(13-p for p in can_grow[-n:]))
    return 30*(best-floor(d))


def cases(k):
    idx = range(k)
    pairs = list(combinations(idx, 2))
    for row in combinations_with_replacement(TYPES, k):
        ds, bs = zip(*row)
        if sum(bs) > 3:
            continue
        due = sum(price(*v) for v in row) + (78*(k == 3)-60)*UNIT
        # All choices with at least two marked contacts. The loss lower
        # bound is nondecreasing in the union deficit (slope at least 6).
        for n in range(2, k+1):
            eta = max(0, sum(ds)-25+k-n)
            for marked in combinations(ds, n):
                bound = 30*eta+12*max(0, sum(marked)-2*eta)
                assert bound*UNIT >= due

        distinguished = [i for i in idx if row[i] == (9, 0)]
        fees = sum(fee(*v) for v in row)
        for h, t in intersections(ds):
            shared = {key: n for pair, n in zip(pairs, h)
                      for key in (pair, pair[::-1])}
            directions = [(i, j) for (i, j), n in shared.items() if n == 1 and bs[j]]
            for flags in product((0, 1), repeat=len(directions)):
                # (i,j) means a bare edge from partner j into root i's link.
                blocked = {a for a, z in zip(directions, flags) if z}
                if not t and any(sum(j == v for i, j in blocked) > bs[v] for v in idx):
                    continue
                gains = []
                for i, d in enumerate(ds):
                    free = sum(shared[i, j] == 0 for j in idx if i != j)
                    grow = tuple(ds[j] for j in idx if i != j
                                 and shared[i, j] <= 1 and (i, j) not in blocked)
                    private = any((i, j) in blocked or (shared[i, j] == 2 and bs[j] <= 1)
                                  for j in idx if i != j)
                    gains.append(payment(d, free, grow, private))
                surplus = 30*sum(h)*UNIT - due
                assert surplus + sum(g*(UNIT//(13-d)) for g, d in zip(gains, ds)) >= 0
                for size in range(len(distinguished)+1):
                    for chosen in combinations(distinguished, size):
                        available = surplus + sum(g*(UNIT//(13-d-(i in chosen)))
                                                  for i, (g, d) in enumerate(zip(gains, ds)))
                        bonus = 5*size*UNIT//2
                        assert available >= bonus
                        exception = available < fees + bonus
                        if exception:
                            assert row == ((9, 0), (9, 1), (9, 1))
                            assert h == (2, 2, 1) and t == 0 and blocked == {(1, 2), (2, 1)}
                        yield exception


def totals():
    # Try all three-edge shapes, writing fees in half units and exempting
    # every leaf that can occur in a doubly blocked exception.
    charges = set()
    for edges in combinations(combinations(range(6), 2), 3):
        adj = [{x for edge in edges if v in edge for x in edge if x != v} for v in range(6)]
        if any(adj[x] & adj[y] for x, y in edges):
            continue
        leaves = [v for v, a in enumerate(adj) if len(a) == 1]
        exempt = {v for v in leaves for w in leaves if v != w and adj[v] == adj[w]}
        charges.add(sum((0, 27, 120, 180)[len(a)] for v, a in enumerate(adj)
                        if v not in exempt))
    assert charges == {162, 174, 180, 294}
    budget = 25*690 + 42*60 + 3*102 - 660*28 - 78*15
    assert budget == 426 < 450
    assert [(m, c) for m in range(1, 43) for c in range(3*m+2, 7*m+1)
            if 102*c-168*m <= budget] == [(1, 5)]
    assert 210*6-690 > 78+budget
    left = budget-(102*5-168)
    assert left == 84 and left-min(charges)//2 == 3
    singletons = 5 + 14*3 + 27*2 - 97
    assert singletons == 4 and (15-singletons)*5 > 2*3


# Independent cross-edge test. Only pairs occur in the emitted zero-bare
# profiles. A four-set thus suffices, and no branching is needed.
@cache
def safe_fours(base):
    def independent(mask):
        return all(not (mask >> i & 1 and mask & x) for i, x in enumerate(base))
    independent_masks = {m for m in range(256) if independent(m)}
    fours = [m for m in range(256) if m.bit_count() == 4
             and all(m & x in independent_masks for i, x in enumerate(base) if m >> i & 1)]
    return independent_masks, fours


@cache
def clauses(base, part):
    independent, fours = safe_fours(base)
    edges = [(i, j) for i in (0, 1) for j in (2, 3)
             if part[i] & part[j] in independent]
    return {tuple((i, j) for i, j in edges if s & part[i] & part[j])
            for s in fours if all(x & s in independent for x in part)}


def cross(line):
    root, *groups = line.split('/')
    assert root.startswith('R 0 ') and len(groups) == 7
    base = tuple(map(int, root.split()[2:]))
    assert len(base) == 8
    pairs = [tuple(map(int, g.split())) for g in groups]
    assert all(len(p) == 2 for p in pairs)
    masks = sum(pairs, ())
    extra = [max(0, x.bit_count()+sum(m >> i & 1 for m in masks)-8)
             for i, x in enumerate(base)]
    room = [(14, 13, 12, 10, 4)[extra[i]]-sum(v for j, v in enumerate(extra) if x >> j & 1)
            for i, x in enumerate(base)]
    if min(room) < 0:
        return 'base'
    adj = [set() for _ in masks]
    alternatives = []
    for i, j in combinations(range(7), 2):
        for disjunction in clauses(base, pairs[i]+pairs[j]):
            edges = [(2*i+x, 2*j+y-2) for x, y in disjunction]
            assert edges
            if len(edges) == 1:
                (x, y), = edges
                adj[x].add(y)
                adj[y].add(x)
            else:
                alternatives.append(edges)
    for i, a in enumerate(adj):
        for j in a:
            common = a & adj[j]
            if any(adj[w] & common or masks[w] & masks[i] & masks[j] for w in common):
                return 'forced K4'
    # In the unique residual profile, either way the neighbours of base
    # vertex 1 use at least two more units, with only one left.
    assert [(6, 13), (7, 12)] in alternatives and room[1] == 1
    for x, y in ((6, 13), (7, 12)):
        assert y not in adj[x]
        assert sum(max(0, m.bit_count()+len(adj[v])+(v in (x, y))-8)
                   for v, m in enumerate(masks) if m & 2) >= 2
    return 'degree disjunction'


def profiles():
    source = Path(__file__).resolve().parents[2]/'hall/edge111/Saturation/Profiles.cpp'
    with tempfile.TemporaryDirectory(dir=Path(__file__).resolve().parent) as tmp:
        binary = Path(tmp)/'profiles'
        subprocess.run(['g++', '-std=c++17', '-O3', source, '-o', binary], check=True)
        # The full b=1 search is checked by the upstream replay.
        output = subprocess.check_output([binary, '1', '0'], text=True)
    assert 'bare 0 size 8 classes 75 ' in output
    counts = Counter(cross(line) for line in output.splitlines() if line.startswith('R '))
    assert counts == {'base': 749, 'forced K4': 2340, 'degree disjunction': 1}
    print('Restoration', dict(sorted(counts.items())))


if __name__ == '__main__':
    basics()
    for k, total, exceptions in [(2, 996, 0), (3, 35636, 2)]:
        result = Counter(cases(k))
        assert result[True] == exceptions and result.total() == total
        print('Spokes', k, total, exceptions)
    totals()
    profiles()
