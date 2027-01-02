"""SparseSites. Check adaptive failure certificates and the actual construction."""
from itertools import combinations
from cut_rewiring import conflicts, edge, powers, safe


def check_charges():
    # A real link on the base with one bare neighbour and two edge blockers.
    base = set(range(5))
    x = 5
    old = {edge(x, i) for i in base} | {edge(1, 2), edge(3, 4)}
    blocks = [s-{x} for s in conflicts(base | {x}, old) if x in s]
    assert len(blocks) == 3
    seen = set()

    def visit(family, leftover):
        union = set().union(*family)
        hits = lambda s: all(b & s for b in blocks)
        if hits(union):
            cost = min(k for k in range(1, len(family)+1)
                       if any(hits(set().union(*t)) for t in combinations(family, k)))
            seen.add(min(3, cost))
            if cost == 1:
                assert any(hits(r) for r in family)
            if cost == 2:
                assert any(hits(a | b) and not hits(a) and not hits(b)
                           for a, b in combinations(family, 2))
            if cost >= 3:
                def branch(paid):
                    if hits(paid) or len(paid) == 5:
                        assert sum(bool(r & paid) for r in family) >= 3
                        return
                    b = next(t for t in blocks if not t & paid)
                    assert b & union
                    for v in b & union:
                        branch(paid | {v})
                branch(set())
            return
        for b in powers(leftover):
            if 1 <= len(b) <= 2:
                visit(family+[b], leftover-b)

    visit([], base)
    assert seen == {2, 3}
    # One payment can cover both blockers in a two-bare-neighbour link.
    old = {edge(x, i) for i in (0, 1)}
    blocks = [s-{x} for s in conflicts(base | {x}, old) if x in s]
    visit([], base)
    assert seen == {1, 2, 3}


def check_sublist():
    # Many links: every subset of a bipartite pair family, plus singletons.
    base = set(range(7))
    possible = [edge(i, j) for i in (0, 1) for j in range(2, 6)]
    options = powers(base)
    for selected in powers(possible):
        for extra in [[], [frozenset({6})]]:
            blocks = list(selected)+extra
            for limit in [1, 2, 3]:
                packing, used = [], set()
                for b in blocks:
                    if not used & b:
                        packing.append(b)
                        used |= b
                if len(packing) > limit:
                    sub = set(packing[:limit+1])
                else:
                    sub = set()
                    for v in used:
                        if {v} in blocks:
                            sub.add(frozenset({v}))
                        else:
                            sub.update([b for b in blocks if v in b][:limit+1])
                assert len(sub) <= 2*limit*(limit+1)+1
                for row in options:
                    if len(row) <= limit and all(row & b for b in sub):
                        assert all(row & b for b in blocks)


def check_output():
    # First centre takes a triangle pair, second must route round that pair.
    bases = [{0, 1, 2}, {3, 4, 5}]
    centres = [6, 7]
    old = {edge(0, 1), edge(4, 5), edge(6, 0), edge(6, 1), edge(6, 3),
           edge(7, 0), edge(7, 1), edge(7, 2), edge(7, 4), edge(7, 5)}
    v = set(range(8))
    bad = conflicts(v, old)
    assert all(not any(c <= b for c in bad) for b in bases)
    rows, used = {}, set()
    for x in centres:
        row = set()
        for b in bases:
            opts = [c-{x} for c in bad if x in c and c-{x} <= b]
            row.update(next(t for t in opts if not t & used))
        used |= row
        rows[x+2] = row
    assert rows == {8: {0, 1, 3}, 9: {2, 4, 5}}
    count = 0
    for deleted in powers(v):
        h = v-deleted
        sites = {x+2 for x in centres if x in h}
        host = {e for e in old if e <= h}
        for adjacent in [False, True]:
            template = {edge(8, 9)} if adjacent and len(sites) == 2 else set()
            out = host | template | {edge(y, a) for y in sites for a in rows[y] & h}
            forbidden = conflicts(h | sites, out)
            assert (conflicts(h, host) | template) <= forbidden
            assert not any(all(edge(i, j) in out for i, j in combinations(four, 2))
                           for four in combinations(h | sites, 4))
            for choice in safe(h | sites, out):
                assert all(len(b-choice) >= len(choice & sites) for b in bases)
                count += 1
    return count


if __name__ == "__main__":
    check_charges()
    check_sublist()
    print("Three exposure branches and overlap sublists passed. Safe output selections checked:", check_output())
