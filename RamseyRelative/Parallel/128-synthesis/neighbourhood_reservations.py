"""Finite joint decoder and incidence checks for NeighbourhoodReservations.md."""
from itertools import combinations
from cut_rewiring import conflicts, edge, powers
from matched_contacts import nb


def run(triangles):
    # Path with independent endpoints. Those sites reuse point 0 across
    # different indices. Centre 13 pays for one preliminary deletion.
    base = set(range(10))
    old = base | {10, 11, 12, 13}
    sites = {14, 15, 16}
    template = {edge(14, 15), edge(15, 16)}
    z = 17
    banks = [{0, 1, 2, 5, 7}, {0, 3, 4, 5, 7}]
    contacts = [{0, 1, 2, 9}, {5, 6}, {0, 3, 4}, {7, 8}]
    g = {edge(10+i, v) for i, row in enumerate(contacts) for v in row}
    if triangles:
        g |= {edge(1, 2), edge(3, 4)}
    bad = conflicts(old, g)
    lists = [[{1, 2} if triangles else {1}, {5}, {0}, {7}],
             [{0}, {5}, {3, 4} if triangles else {3}, {7}]]
    for bank, records in zip(banks, lists):
        assert sum(map(len, records)) == len(set.union(*records))
        for i, block in enumerate(records):
            assert block <= bank and block | {10+i} in bad
    rows = {14+i: lists[0][i] | lists[1][i] for i in range(3)}
    assert rows[14] & rows[16] == {0}
    assert all(not rows[i] & rows[j] for i, j in template)
    for v, row in rows.items():
        hood = nb(g, v-4)
        assert row <= hood and not row & nb(g, 13)
        assert sum(len(row & a) for a in banks) <= sum(len(hood & a) for a in banks)
    cap = len(base)
    choices = [u for u in powers(old) if not any(c <= u for c in bad)]
    assert max(map(len, choices)) == cap
    for u in choices:
        if len(u) > cap-2:
            assert any(len(a-u) <= cap-len(u) for a in banks)

    f = g | template | {edge(v, t) for v in sites for t in rows[v]}
    f.add(edge(13, 14))
    f |= {edge(z, t) for t in nb(g, 13) | nb(template, 14)}
    out = old | sites | {z}
    new_bad = conflicts(out, f)
    assert bad <= new_bad and template <= new_bad
    assert all(not set.intersection(*(nb(f, i) for i in c))
               for c in new_bad if len(c) == 3)
    states, high = set(), 0
    for fresh in powers(sites | {z}):
        tests = [c & old for c in new_bad-bad if c-old <= fresh]
        for u in choices:
            if any(c <= u for c in tests):
                continue
            t, j = set(u), set(fresh & sites)
            if z in fresh:
                if 13 in t:
                    j.add(14)
                    states.add("virtual")
                else:
                    t.add(13)
                    states.add("restored")
            if {14, 16} <= fresh:
                states.add("reuse")
            assert not any(c <= t for c in bad)
            assert not any(c <= j for c in template)
            assert len(t)+len(j) == len(u)+len(fresh)
            for a in banks:
                assert len(a-t) >= len(j)
            high = max(high, len(t)+len(j))
    assert high == cap and states == {"virtual", "restored", "reuse"}


if __name__ == "__main__":
    run(False)
    run(True)
    print("Shared reservations, bare and triangle blockers, and matched decoding passed.")
