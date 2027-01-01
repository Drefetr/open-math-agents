"""Small finite checks of DisjointBanks. No asymptotic or Ramsey estimates."""
from itertools import combinations, product
from private_banks import maxima, record
from record_splits import conflicts, e, rank, safe, subsets


def template(base):
    v = set(range(base, base+13))
    return v, {e(i, base+(i-base+j) % 13) for i in v for j in (1, 5)}


def bank():
    # Disjoint modules to check reservation mechanics given robustness.
    pieces = [template(i*13) for i in range(4)]
    g = set.union(*(f for _, f in pieces))
    v = set.union(*(w for w, _ in pieces))
    assert conflicts(v, g) == g
    kept, witnesses, cols = set(), [], []
    for w, f in pieces:
        tops = maxima(w, f)
        assert all(any(not y.intersection(s) for s in tops)
                   for y in map(set, combinations(w, 3)))
        x = min(w)
        d = {a for a in w-{x} if e(a, x) in g}
        live = [s for s in tops if x not in s]
        for p in sorted(d):
            if all(s & (d-{p}) for s in live):
                d.remove(p)
        p, q = sorted(d)[:2]
        s, t = [next(s for s in live if s & d == {i}) for i in (p, q)]
        reserved, endpoints, _ = record(s, t, p, q, g)
        row = {a for a in t if e(a, p) in g}
        assert row
        used = reserved | row | {x}
        assert not any(a & kept and a & used for a in g)
        kept.update(used)
        witnesses.extend((s, t))
        cols.extend(endpoints)
    assert all(s & set(cols) == {col} for s, col in zip(witnesses, cols))
    print("Eight identity columns and four disjoint contact reservations")


def large_rows():
    # One template with a positive order gain and one universal competitor.
    sites, h = template(0)
    m = 11
    labels = list(range(m))
    rows = [{100+i*(m*m+1)+k for k in range(m*m+1)} for i in labels]
    extra = {e(v, z) for v in sites for i in labels
             if i != v and e(i, v) in h for z in rows[i]}
    # Mates of row points and the common point form pendant pairs.
    assert conflicts(sites | set.union(*rows), h | extra) == h | extra
    count = 0
    for j in subsets(sites):
        if not j or not safe(j, h):
            continue
        d = {i for i in labels if any(i != v and e(i, v) in h for v in j)}
        assert len(d) >= len(j)+1
        assert all(any(e(v, z) in extra for v in j) == (i in d)
                   for i in labels for z in rows[i])
        # Each tested leaf is lost. All mate pairs still pay at most one.
        assert m*m*m+1+m-len(d)+len(j) <= m*m*m+1+m
        count += 1
    print(count, "nonempty independent choices, gain", len(sites)-m)


def fresh():
    # Each pivot has a listed bare or triangle blocker and an unlisted one.
    # A separate common neighbour tests the projection and packing distinction.
    piv = set(range(3))
    sites = set(range(10, 15))
    h = {e(v, 10+(v-9) % 5) for v in sites}
    labels = [10, 10, 12]
    g = set()
    rows = [{20}, {21, 22}, {23}]
    unseen = [{24, 25}, {26}, {27}]
    for i in sorted(piv):
        for a in (rows[i], unseen[i], {28}):
            g.update(e(i, x) for x in a)
            if len(a) == 2:
                g.add(frozenset(a))
    g.update([e(20, 30), e(21, 31), e(23, 32), e(24, 29), e(25, 29)])
    w = set(range(20, 33))
    bad = conflicts(w | piv, g)
    c = rank(w | piv, bad)
    count = triples = 0
    for y in (set(), {22}, {24}, {26, 27}):
        out = h | {a for a in g if a <= w-y}
        out |= {e(v, x) for v in sites for i in piv if v != labels[i]
                and e(v, labels[i]) in h for x in rows[i]-y}
        frozen = conflicts((w-y) | sites, out)
        for j in subsets(sites):
            if not j or not safe(j, h):
                continue
            d = {i for i in piv if any(v != labels[i] and e(v, labels[i]) in h
                                       for v in j)}
            for old in subsets(w-y):
                if not safe(j | old, frozen):
                    continue
                assert safe(old, bad) and all(not rows[i] <= old for i in d)
                a = c-len(old)
                if a >= len(j) or len(d) <= a:
                    continue
                pack = [t for t in bad if t <= old | d]
                used = set()
                for t in sorted(pack, key=lambda t: (-len(t), sorted(t))):
                    i, = t & d
                    assert t-rows[i]-d
                    if not t & used:
                        used.update(t)
                        triples += len(t) == 3
                assert len(used & d)*3 >= len(d)-a
                options = [sorted(t-d-rows[next(iter(t & d))]) for t in pack]
                for points in product(*options):
                    edges = {frozenset(t & d | {x}) for x, t in zip(points, pack)}
                    u = set().union(*edges)
                    assert len(u)-rank(u, edges) >= len(d)-a
                count += 1
    print(count, "active comparisons,", triples, "fresh triangles")
    assert triples and count


if __name__ == "__main__":
    bank()
    large_rows()
    fresh()
