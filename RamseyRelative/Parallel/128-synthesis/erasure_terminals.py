"""Finite regression of ErasureTerminals. Standard library only."""
from itertools import combinations, product
from record_splits import e, pairs, safe, subsets, conflicts, rank
from activation_depth import spend


def switches():
    # Three pentagons. For each designated edge, avoid both endpoints
    # of all other designated edges, using the same background on a swap.
    v = set(range(15))
    edges = {e(i, i-4 if i%5 == 4 else i+1) for i in v}
    bank = [e(i, i+1) for i in range(0, 15, 5)]
    f = conflicts(v, edges)
    c = rank(v, f)
    for a in bank:
        w = {2, 4, 7, 9, 12, 14} - {min(a)+2, min(a)+4}
        w |= a | {min(a)+3}
        assert len(w) == c+1 and safe(w, conflicts(v, edges-{a}))
        assert all(safe(w-{x}, f) for x in a)
        for b in bank:
            if a != b:
                assert not w & b
                assert all(not safe((w-a) | {x}, f) for x in b)
    # The same column can require identical blockers in two exact rows.
    for z in subsets({2, 4, 7, 9, 12, 14}):
        for a in bank:
            base = ({2, 4, 7, 9, 12, 14} - {min(a)+2, min(a)+4}) | {min(a)+3}
            failed = [b for b in bank if b != a and any(
                safe((base-z) | {x}, f) for x in b)]
            assert len(failed) <= len(z)
    # A marked erasure with supported spokes and a spare tip.
    v = set(range(9))
    edges = set(pairs(range(3)))
    for z, (i, j) in enumerate(combinations(range(3), 2), 3):
        edges.update([e(z, i), e(z, j), e(z, z+3)])
    f = conflicts(v, edges)
    assert rank(v, f) == 5
    w = {0, 1, 2, 6, 7, 8}
    for a in pairs(range(3)):
        assert safe(w, conflicts(v, edges-{a}))
        assert all(safe(w-{x}, f) for x in a)


def check(bank, w, edges, anchors, c, selections):
    u = set().union(*bank)
    f = conflicts(u | w, edges)
    assert all(k in f for k in bank)
    entries = {v: [a-{v} for a in f if v in a and a-{v} <= w]
               for v in u}
    rows = {(i, b) for i in anchors for b in entries[i]}
    live, records, removed = spend(w, edges, f, rows, set())
    count = 0
    for s in selections:
        assert safe(s, f)
        tested = {i for i in anchors if not any(
            j == i and b <= s for j, b in live)}
        gap = len(tested) - (c-len(s))
        if gap <= 0:
            continue
        left, used = set(s), set()
        for _ in range((gap+12)//13):
            for i, k in zip(anchors, bank):
                if i in tested and all(any(b <= left for b in entries[x])
                                       for x in k):
                    break
            else:
                raise AssertionError('no complete package')
            tested.remove(i)
            b = {x: next(a for a in entries[x] if a <= left) for x in k}
            points = set().union(*b.values())
            assert len(points) >= 2
            first = min(removed[i, x] for x in b[i] if (i, x) in removed)
            package = k | points | records[first]
            assert not package & used
            used.update(package)
            before = len(left)
            left -= points
            for r in records:
                if points & r:
                    left -= r
            assert before-len(left) <= 12
            count += 1
    return count


def packages():
    # Six-cycle. The two rows can share one point, or remain disjoint.
    bank = [e(0, 1), e(3, 4)]
    w = {2, 5}
    edges = {e(i, (i+1)%6) for i in range(6)}
    assert sum(check(bank, w, edges, a, 3, subsets(w))
               for a in product(*bank)) > 0
    # Two triangles with a shared bare contact. Two more singleton
    # contacts on each triangle. Repeat independently to require several hits.
    bank, w, edges, anchors = [], set(), set(), []
    for z in range(0, 330, 11):
        for i in (z, z+3):
            k = frozenset(range(i, i+3))
            bank.append(k)
            anchors.append(i)
            edges.update(pairs(k))
            edges.update([e(i, z+6), e(i+1, 7+z+2*(i != z)),
                          e(i+2, 8+z+2*(i != z))])
        w.update(range(z+6, z+11))
    v = set(range(11))
    c = rank(v, conflicts(v, {a for a in edges if a <= v}))
    assert c == 6 and check(bank, w, edges, anchors, c*30, [w]) >= 3
    # A pair blocker in each row, sharing a point. The other endpoint
    # in each module has a singleton blocker.
    bank = [e(0, 1), e(2, 3)]
    w = set(range(4, 9))
    edges = set(bank) | set(pairs([0, 4, 5])) | set(pairs([2, 4, 6]))
    edges.update([e(1, 7), e(3, 8)])
    c = rank(w | set(range(4)), conflicts(w | set(range(4)), edges))
    assert check(bank, w, edges, [0, 2], c, [w]) == 1


if __name__ == '__main__':
    switches()
    packages()
    print('OK: exact switches, complete alternatives, shared tips, repeated packages')
