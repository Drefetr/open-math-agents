"""Explicit signed host and brute-force check of the input and actual output."""
from itertools import combinations
from check import CASES, independent, pairs, rows, triangle_free


def isets(vertices, edges, size):
    return [set(t) for t in combinations(sorted(vertices), size) if independent(t, edges)]


def example():
    # 0..3 links, 4,5 contacts, 6,7 connector, 8,9 isolates in B,
    # 10 closes C7, 11..14 link neighbours, 15,16 switches, 17 root, 18 p.
    links = set(range(4))
    ext = set(range(4, 17))
    vertices = set(range(19))
    plus = {(0, 3), (1, 2), (0, 17), (1, 17)}
    minus = {(0, 2), (1, 3), (2, 17), (3, 17)}
    bare = {(17, 18), (4, 18), (5, 18), (0, 8), (1, 9),
            (4, 6), (6, 7), (5, 7), (5, 9), (9, 10), (8, 10), (4, 8),
            (11, 15), (13, 15), (12, 16), (14, 16), (15, 16)}
    bare |= {(i, 11 + i) for i in links}
    host = bare | plus | minus
    triangles = [set(t) for t in combinations(sorted(vertices), 3)
                 if all(e in host for e in combinations(t, 2))]
    assert len(triangles) == 4
    assert {e for e in host if any(set(e) <= t for t in triangles)} == plus | minus
    assert all(not all(e in host for e in combinations(q, 2))
               for q in combinations(sorted(vertices), 4))
    assert triangle_free(vertices, bare | plus) and triangle_free(vertices, bare | minus)

    def safe(t):
        return independent(t, bare) and not any(q <= t for q in triangles)

    assert not any(safe(set(t)) for t in combinations(vertices, 9))
    assert safe({17, 4, 5, 10, 11, 12, 13, 14})
    side = bare | plus
    k = (ext | links) - {4, 5}
    assert not isets(k, side, 8)
    tops = isets(ext, side, 7)
    nears = isets(ext, side, 6)
    assert tops and not isets(ext, side, 8)
    link_rows = [{q for q in ext if (i, q) in side} for i in range(4)]
    assert all(t & row for t in tops for row in link_rows)
    for i, j in [(0, 1), (2, 3)]:
        assert all(t & (link_rows[i] | link_rows[j]) for t in nears)
    mixed = [[t for t in nears if not t & (link_rows[i] | link_rows[j])]
             for i, j in [(0, 2), (1, 3)]]
    assert all(mixed) and all(t & {4, 5} for t in sum(mixed, []))
    assert not set.intersection(*sum(mixed, []))
    assert {frozenset(t & {4, 5}) for t in sum(mixed, [])} == {
        frozenset([4]), frozenset([5]), frozenset([4, 5])}
    boundary = {j for i, j in side if i in {4, 5} and j in k}
    assert boundary == {6, 7, 8, 9}
    assert {e for e in side if set(e) <= boundary} == {(6, 7)}
    witness = {0, 2, 10, 12, 14, 15}
    assert independent(witness | {6, 7}, side - {(6, 7)})
    for i in (6, 7):
        assert independent(witness | {i}, side)
        assert (witness | {i}) & boundary == {i}
    # Directly materialize and test the order-20 output.
    q = ext - {4, 5, 6, 7}
    old = [{j for j in q if (i, j) in side} for i in range(8)]
    assert old[4].isdisjoint(old[5])
    out = {(i, j) for i, j in side if i in q and j in q}
    out |= {(17 + i, 17 + j) for i, j in pairs(CASES["shore"][1])}
    out |= {(i, 17 + j) for j, row in enumerate(rows("shore", old)) for i in row}
    result = q | set(range(17, 28))
    assert len(result) == 20 and triangle_free(result, out)
    assert not isets(result, out, 9) and isets(result, out, 8)
    print("example N 19 C 8, plus tops", len(tops), "nears", len(nears),
          "mixed", *(len(m) for m in mixed), "output 20 alpha 8")


if __name__ == "__main__":
    example()
