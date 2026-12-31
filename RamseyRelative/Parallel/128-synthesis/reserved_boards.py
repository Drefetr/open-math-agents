"""Controls for ReservedBoards.md. Uses the existing closure cut."""
from itertools import product
from cut_rewiring import edge, powers, rank, safe
from tip_charges import closure
from pivot_forests import matching, triangle


def prune(lists, rho):
    original = len(lists)
    paid = set()
    while lists:
        z = closure(lists, rho)
        if not z:
            break
        assert sum(t <= z for t in lists.values()) > rho*len(z)
        lists = {e: t-z for e, t in lists.items() if not e & z and t-z}
        paid.update(z)
    assert rho*len(paid) <= original-len(lists)
    assert any(all(assignment.count(z) <= rho for z in assignment)
               for assignment in product(*lists.values()))
    return paid


def cover_check(boards, labels, h, rho):
    # For each Z, use all labels whose records are covered.
    v = set().union(*(r for b in boards for _, r in b))
    q = len(boards)
    for z in powers(v):
        a = labels - {i for b in boards for i, r in b if not r & z}
        assert (rho+1)*len(z) >= q*(len(a)-h)
    for b in boards:
        for z in powers(set().union(*(r for _, r in b))):
            # All enlarged triples in these examples use support 9.
            ordinary = [(i, r-{9} if len(r) == 3 else r) for i, r in b]
            a = labels - {i for i, r in ordinary if not r & z}
            assert len(a)-h <= len(z)


def collisions():
    g = {edge(2, 9)}
    for i in range(2):
        for tip in (i, 9):
            triangle(g, tip, 3+2*i, 4+2*i)
    v = set().union(*g)
    exterior = v-{0, 1, 2}
    ext = {e for e in g if e <= exterior}
    selections = [{3, 4}, {5, 6}, {9}]
    assert all(s in safe(exterior, ext) for s in selections)
    assert rank(v, g) == 5
    boards = [[(i, s | {9})] for i, s in enumerate(selections)]
    assert matching([(i, s) for i, s in enumerate(selections)]) == 3
    assert matching(sum(boards, [])) == 1
    # Tight local count for the lists, using their actual ordinary
    # cover deficiency 2, not claiming deficit 2 in this host.
    cover_check(boards, {0, 1, 2}, 2, 2)
    assert 2*1 < len(boards)*(3-2) == (2+1)*1
    lists = {frozenset(s): {9} for s in selections[:2]}
    assert prune(lists, 1) == {9}
    assert not prune(lists, 2)


def many_boards():
    # Disjoint triangles with both pivots in P and one tip per board.
    # Every owner order gives deficiency p-1. Verify a mixed orientation.
    p = set(range(20))
    boards = [[(2*i+i%2, {20+i})] for i in range(10)]
    cover_check(boards, p, 19, 1)
    assert matching(sum(boards, [])) == 10


if __name__ == "__main__":
    collisions()
    many_boards()
    assert prune({edge(0, 1): {4}, edge(2, 3): {4},
                  edge(5, 6): {4, 7}, edge(7, 8): {9}}, 1) == {4}
    print("Tip pruning, cross-role collision, cover prices and ten boards passed")
