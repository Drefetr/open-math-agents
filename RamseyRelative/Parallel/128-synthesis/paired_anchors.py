"""Small controls for PairedAnchors.md."""
from itertools import combinations, product
from cut_rewiring import conflicts, edge, powers


def independent(s, g):
    return not any(e <= s for e in g)


def module():
    old, sites = set(range(5)), set(range(5, 10))
    g = {edge(x, y) for x, y in combinations(old | sites, 2)
         if (x-y) % 5 in (1, 4)}
    assert conflicts(old | sites, g) == g
    choices = [s for s in powers(old | sites) if independent(s, g)]
    tops = [s for s in choices if len(s) == 4]
    assert len(tops) == 5 and max(map(len, choices)) == 4
    assert all(any(t.isdisjoint(s) for t in tops) for s in choices)
    for keep in powers(sites):
        price = max(len(u)+sum(x+5 in keep for x in u)
                    for u in powers(old) if independent(u, g))
        assert price == max(len(s) for s in choices if s <= old | keep)
    # A pentagon with an anchor edge removed leaves the path 10-11-12.
    d = {10, 11, 12}
    f = {edge(10, 11), edge(11, 12)}
    for sides, drop in [(({5, 7}, {6}), 1), (({5}, {6}), 0)]:
        rows = {10: sides[0], 11: set(), 12: sides[1]}
        out = g | f | {edge(i, x) for i in d for x in rows[i]}
        assert conflicts(old | sites | d, out) == out
        assert max(len(s) for s in choices if not s & set.union(*sides)) == 4-drop
        total = []
        for j in powers(d):
            if not independent(j, f):
                continue
            hit = set.union(set(), *(rows[i] for i in j))
            allowed = max(len(s) for s in choices if not s & hit)
            assert allowed+len(j) <= 4+2-drop
            total.append(allowed+len(j))
        assert max(total) == 6-drop
    print("Actual doubled pentagon, both removal prices and no independent transversal")


def simultaneous():
    # Independent choices of tails in two disjoint pentagons.
    for credit in product((0, 1), repeat=2):
        lam = min(2-len(i)+sum(credit[h] for h in i) for i in powers(range(2)))
        assert lam == sum(credit)
        for j in product((set(), {0}, {1}, {2}, {0, 2}), repeat=2):
            both = {i for i in range(2) if {0, 2} <= j[i]}
            size = sum(map(len, j))
            assert size+2-len(both) <= 4
            assert size+8-sum(credit[i] for i in both) <= 8+4-lam
    print("Simultaneous partial and full credits passed")


if __name__ == "__main__":
    module()
    simultaneous()
