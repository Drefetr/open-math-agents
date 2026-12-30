"""Finite link checks for Fourteen.md. No cap or graph order is specified."""
from itertools import combinations, permutations, product

V = set("01234567")
I = set(range(4))
pairs = ["01", "23", "45", "67"]
A = "01 23 45 67 56 47 04 16 25 37"
B = "01 23 45 67 02 27 47 04 16 35"
L = "01 02 04 13 16 23 27 35 45 46 67"
M = "01 02 04 13 16 23 27 35 45 47 67"


def classify():
    # All labelled versions of the two proposed eleven-edge patterns.
    known = set()
    for p in permutations(pairs):
        for bits in product([0, 1], repeat=4):
            labels = "".join(s[::-1] if b else s for s, b in zip(p, bits))
            for graph in (L, M):
                known.add(frozenset("".join(sorted(labels[int(i)] for i in e))
                                    for e in graph.split()))
    edges = ["".join(e) for e in combinations(sorted(V), 2) if "".join(e) not in pairs]
    trans = [set(t) for t in product(*pairs)]
    found = set()
    for more in combinations(edges, 7):
        deg = [1] * 8
        for e in more:
            for v in e:
                deg[int(v)] += 1
        if min(deg) < 2 or max(deg) > 3:
            continue
        g = frozenset(pairs + list(more))
        if any(a+b in g and a+c in g and b+c in g for a,b,c in combinations(sorted(V),3)):
            continue
        if any(all(not set(e) <= t for e in more) for t in trans):
            continue
        found.add(g)
    assert found == known
    print(len(found), "labelled eleven-edge links covered")


def setup(graph):
    global own, joins
    edges = list(map(set, graph.split()))

    def reps(indices):
        return [set(t) for t in product(*(pairs[i] for i in indices))
                if not any(e <= set(t) for e in edges)]

    def own(x):
        return {i for i in I if all(set(x) & t for t in reps(I - {i}))}

    def joins(x, y, left=None, right=None):
        return all(i != j and any(not t & set(x+y) for t in reps(I - {i,j}))
                   for i in (own(x) if left is None else left)
                   for j in (own(y) if right is None else right))


def check():
    setup(A)
    assert own("02") == {2} and own("13") == {3}
    assert joins("035","02") and joins("036","13")
    setup(L)
    assert not own("47") and not own("56")
    assert own("37") and own("57") and joins("37","57")
    setup(M)
    for x,y in [("17","67"),("34","45"),("14","46"),("37","57")]:
        assert own(x) and own(y) and joins(x,y)
    for x,i in [("06",2),("26",3),("05",2),("25",3)]:
        assert i in own(x) and joins(x,"56",{i})
    assert own("06")=={0,2} and joins("06","01",{0})
    setup(B)
    tests = ["601","176","523","345","126","146","305","375"]
    for a,b,c in tests:
        assert own(a+b) and own(b+c) and joins(a+b,b+c)
    assert own("012")=={1,2,3} and joins("012","06")
    # Ownership-only returns and the single-corner exception.
    assert own("06")=={0} and own("03")=={2} and own("05")=={1}
    assert own("036")=={0,2} and joins("036","05",{2})
    assert own("056")=={0,1} and joins("056","03",{1})
    assert all(not set(e)<=set("17") for e in B.split())
    # Check that the relabellings invoked preserve both the link and matching.
    for u,w in [("16","35"),("35","16")]:
        for a,c in permutations(u):
            for d,e in permutations(w):
                mate = lambda x: str(int(x)^1)
                rename = dict(zip("01672354",[mate(a),a,c,mate(c),mate(d),d,e,mate(e)]))
                for family in (pairs,B.split()):
                    assert {"".join(sorted(rename[x] for x in f)) for f in family}==set(family)
    print("Ownership and join checks passed")


if __name__ == "__main__":
    check()
    classify()
