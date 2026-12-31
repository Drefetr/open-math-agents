"""Controls for PrivatePayments.md. No numerical Ramsey input."""
from fractions import Fraction
from itertools import product
from cut_rewiring import powers


def replay(rows, hit, exceptional, prefer):
    sites = set(range(len(rows)))
    for w in hit:
        assert sum(any(b & hit == {w} for b in row) for row in rows) >= 2
    pending = set(sites)
    paid, pointers, bits, roots = {}, {}, {}, {}
    order, groups = [], []
    while pending:
        root = min(pending & exceptional or pending)
        roots[root] = root in exceptional
        group = []
        start = set(paid)
        while True:
            links = {v: [w for b in rows[v] for w in b if w in paid]
                     for v in pending}
            if group:
                eligible = [v for v in pending if links[v]]
                if not eligible:
                    break
                v = min(eligible)
                pointers[v] = paid[prefer(links[v])]
            else:
                assert not any(links.values())
                v = root
            group.append(v)
            order.append(v)
            pending.remove(v)
            bits[v] = []
            for b in rows[v]:
                if not b.intersection(paid):
                    w = prefer(b & hit)
                    assert any(any(c & hit == {w} for c in rows[u]) for u in pending)
                    paid[w] = (v, len(bits[v]))
                    bits[v].append(sorted(b).index(w))
        assert not bits[group[-1]]
        assert all(b & (set(paid)-start) for b in rows[group[-1]])
        if root not in exceptional:
            assert not exceptional.intersection(group)
        groups.append(len(group))
    assert set(paid) == hit
    # Replay from the record. Only read a row once its site is chosen.
    pending = set(sites)
    exposed, decoded = {}, []
    while pending:
        available = {v for v in pending if pointers.get(v) in exposed}
        v = min(available) if available else min(
            pending & roots.keys(), key=lambda i: (not roots[i], i))
        pending.remove(v)
        decoded.append(v)
        if available:
            assert any(exposed[pointers[v]] in b for b in rows[v])
        used = 0
        for b in rows[v]:
            if b.isdisjoint(exposed.values()):
                exposed[v, used] = sorted(b)[bits[v][used]]
                used += 1
        assert used == len(bits[v])
    assert decoded == order and exposed == {v: w for w, v in paid.items()}
    return tuple(groups)


def check(rows):
    points = set().union(*(b for row in rows for b in row))
    sites = set(range(len(rows)))
    covers = {j: [p for p in powers(points)
                  if all(b & p for v in j for b in rows[v])]
              for j in powers(sites)}
    cost = {j: min(map(len, opts)) for j, opts in covers.items()}
    r = len(rows)-cost[frozenset(sites)]
    assert r > 0 and all(len(j)-cost[j] < r for j in cost if j != sites)
    return {replay(rows, p, e, prefer)
            for p in covers[frozenset(sites)] if len(p) == len(rows)-r
            for e in powers(sites) for prefer in (min, max)}


def events():
    # Three independent site draws. A singleton event, one equality
    # and a minimal pair failure involving two equal singleton blockers.
    size = 64
    counts = [0]*8
    for a, b, c in product(range(size), repeat=3):
        mask = (a == 0) + 2*(a == b) + 4*(b == c)
        counts[mask] += 1
    supports = [{0}, {0, 1}, {1, 2}]
    weights = [2**len(s)*Fraction(sum(n for mask, n in enumerate(counts)
                                     if mask & (1 << i)), size**3)
               for i, s in enumerate(supports)]
    assert all(sum(w for w, s in zip(weights, supports) if v in s) < Fraction(1, 4)
               for v in range(3))
    for i, w in enumerate(weights):
        for avoid in range(8):
            if avoid & (1 << i):
                continue
            allowed = [mask for mask in range(8) if not mask & avoid]
            assert sum(counts[m] for m in allowed if m & (1 << i)) <= w*sum(
                counts[m] for m in allowed)
    assert counts[0] > 0


if __name__ == "__main__":
    # A two-point blocker can link the incidence graph while the search splits.
    assert (3, 2) in check([[{0, 1}], [{0}], [{1}], [{0}], [{1}]])
    assert (1, 2, 3) in check([[], [{0}], [{0}], [{1}], [{1}, {2}], [{2}]])
    assert (3,) in check([[{0, 2}], [{1, 3}], [{0, 4}, {1, 5}]])
    assert (4,) in check([[{0}, {1}, {2}]]*4)
    events()
    print("Private blockers, record replay, last requests and event conditioning passed.")
