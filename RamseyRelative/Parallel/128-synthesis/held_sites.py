"""Finite search and decoding checks for HeldSites.md, without Ramsey tables."""
from itertools import combinations
from cut_rewiring import powers


def check(rows, optimum, R):
    sites = set(range(len(rows)))
    footprints = [set.union(*row) for row in rows]
    assert len(optimum) == len(rows)-1
    # Independently check minimal failure via all smaller omission sets.
    for points in powers(set.union(*footprints)):
        if len(points) >= len(optimum):
            continue
        covered = sum(all(points & b for b in row) for row in rows)
        assert covered <= len(points)
    for row in rows:
        assert all(b & optimum for b in row)
        assert any(len(set.union(*sub)) == sum(map(len, sub))
                   for sub in combinations(row, R))
    private = {w: {i for i in sites if any(b & optimum == {w} for b in rows[i])}
               for w in optimum}
    assert all(len(s) >= 2 for s in private.values())

    def run(root, choose):
        paid, bits, links, explicit = {}, {}, {}, {}
        order, low, connectors = [], set(), set()
        pending = sites.copy()

        def finish(v, point=None):
            pending.remove(v)
            order.append(v)
            bits[v] = []
            if point is not None:
                explicit[v] = sorted(footprints[v]).index(point)
                paid[point] = (v, -1)
            for b in rows[v]:
                if b.isdisjoint(paid):
                    w = choose(b & optimum)
                    paid[w] = (v, len(bits[v]))
                    bits[v].append(sorted(b).index(w))

        finish(root)
        while True:
            seen = {v: footprints[v] & paid.keys() for v in pending}
            unseen = {v for v in pending if not seen[v]}
            small = {v for v in pending if 0 < 2*len(seen[v]) < R}
            if small:
                v = min(small)
                links[v] = paid[choose(seen[v])]
                low.add(v)
                finish(v)
                continue
            targets = set().union(*(footprints[v] for v in unseen)) & optimum
            moves = {v for v in pending-unseen if targets & footprints[v]}
            if not moves:
                break
            v = min(moves)
            links[v] = paid[choose(seen[v])]
            connectors.add(v)
            finish(v, choose(targets & footprints[v]))
        assert not unseen and pending
        assert len(order)*R <= 4*len(paid)
        assert all(2*len(seen[v]) >= R for v in pending)
        pairs = []
        for w in optimum-paid.keys():
            assert private[w] <= pending
            pairs.append(set(sorted(private[w])[:2]))
        held = max((s for s in powers(pending) if all(not e <= s for e in pairs)),
                   key=len)
        assert len(held)*(len(pending)+2*len(pairs)) >= len(pending)**2
        final = sorted(pending-held)
        for v in final:
            finish(v)
        assert set(paid) == optimum and pending == held
        assert all(b.intersection(paid) for v in held for b in rows[v])

        # Decode in pointer order with no access to the optimum or future lists.
        exposed, decoded = {}, []

        def read(v):
            decoded.append(v)
            if v in links:
                assert exposed[links[v]] in footprints[v]
            if v in explicit:
                exposed[v, -1] = sorted(footprints[v])[explicit[v]]
            used = 0
            for b in rows[v]:
                if b.isdisjoint(exposed.values()):
                    exposed[v, used] = sorted(b)[bits[v][used]]
                    used += 1
            assert used == len(bits[v])

        read(root)
        while low or connectors:
            ready = {v for v in low | connectors if links[v] in exposed}
            assert ready
            v = min(ready & low or ready)
            read(v)
            low.discard(v)
            connectors.discard(v)
        for v in final:
            read(v)
        assert decoded == order
        assert exposed == {address: w for w, address in paid.items()}
        return len(explicit), len(pairs)

    return {run(root, choose) for root in sites for choose in (min, max)}


if __name__ == "__main__":
    # A path of private pairs, with extra contacts forcing high steps.
    def row(points):
        return [{w} for w in points]

    rows = [row(range(4)) for _ in range(4)] + [row([1, 2, 3, 4])]
    rows.extend(row(range(4, 8)) for _ in range(4))
    patterns = check(rows, set(range(8)), 4)
    assert any(c for c, _ in patterns)
    # Remaining private edges on the final sites. Both ends of a triangle
    # blocker can belong to the optimum, and another blocker uses a nonmember.
    rows = [row(range(4)), row(range(4)), row([0, 1, 2, 4]),
            row([0, 1, 3, 4, 5]), row([0, 2, 3, 5, 6]),
            row([1, 2, 3, 6]), row([0, 1, 2, 3]), row([0, 1, 2, 3])]
    rows[2] = [{0, 5}, {1, 7}, {2}, {4}]
    patterns = check(rows, set(range(7)), 4)
    assert any(p for _, p in patterns)
    print("Minimality, low and connecting steps, held sites and replay passed.")
