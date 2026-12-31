"""Small regressions for ArbitraryOwners. No host enumeration."""
from fractions import Fraction
from itertools import combinations

from exchange_prices import triangles
from protected_payment import host, safe, subsets


def cover_first():
    # x tips two owners. Before the cover, w can still witness a contact.
    edges = triangles("abx", "axw", "wxy")
    conflicts = host(edges)
    owners = set("ab")
    assert safe(conflicts, owners)
    assert not safe(conflicts, owners | {"x"})
    assert frozenset("aw") in edges and frozenset("xw") in edges
    exterior = set("xy")  # w has been covered
    assert all(len(t & exterior) < 2 for t in conflicts if t & owners)
    bad = {x for x in exterior if not safe(conflicts, owners | {x})}
    assert bad == {"x"}
    assert all(safe(conflicts, owners | z) for z in subsets(exterior - bad))


def peel():
    # Triangle-free 4-core with tree attachments. The additive price is tight.
    left, right = range(4), range(4, 8)
    edges = [(i, j) for i in left for j in right] + [(0, 8), (8, 9), (9, 10)]
    adj = {i: set() for i in range(11)}
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    assert all(not adj[i] & adj[j] for i, j in edges)
    # Give every edge a different mandatory tip.
    for group in subsets(adj):
        assert sum(a in group and b in group for a, b in edges) <= len(group) + 8
    core, order = set(adj), []
    while True:
        v = next((v for v in core if len(core & adj[v]) <= 3), None)
        if v is None:
            break
        order.append(v)
        core.remove(v)
    assert len(core) == 8
    colours = {}
    for v in reversed(order):
        used = {colours[w] for w in adj[v] if w in colours}
        colours[v] = min(set(range(4)) - used)
    assert all(colours[a] != colours[b] for a, b in edges if a not in core and b not in core)


def partners():
    # All five roles compete for precisely the same majority, saturating Hall.
    owners = range(10)
    offers = {s: {(i, s//5) for i in range(10)} for s in owners}
    assert all(sum(t in row for row in offers.values()) <= 5
               for t in set.union(*offers.values()))
    for count in range(1, len(owners) + 1):
        for group in combinations(owners, count):
            assert len(set.union(*(offers[s] for s in group))) >= 2 * count
    assert len(set.union(*offers.values())) == 20


def powers():
    # Affine exponent inequalities after dividing the savings by lambda.
    # First deficit is worst at the limiting epsilon = 1/2.
    lam = Fraction(1, 2000)
    assert (1 + 100*lam)/2 < 1 - 900*lam
    for saving, contact, banks, owner, exterior in (
            (900, 250, 100, 300, 150), (70, 20, 0, 30, 20)):
        assert saving - 2*contact - banks >= owner
        assert min(contact, saving - 2*contact) - banks >= exterior
    assert 2*70 < 150 and 2*9 < 20
    assert min(3, 9 - 2*3) == 3 and 2*1 < 3


if __name__ == "__main__":
    cover_first()
    peel()
    partners()
    powers()
    print("OK: cover order, sparse remainder, five roles, exponent margins")
