"""Finite controls for PairedExposure.md. No Ramsey tables."""
from cut_rewiring import powers


def verify(rows, t=4):
    sites = set(range(len(rows)))
    footprints = [set.union(*row) for row in rows]
    p = set.union(*footprints)
    assert len(p) == len(rows)+t-1
    # In these controls all points are required. Test the price on all requests.
    for points in powers(p):
        if points == p:
            continue
        n = sum(all(points & b for b in row) for row in rows)
        assert not n or (n < len(rows) and n+t <= len(points))
    private = {x: {v for v in sites if {x} in rows[v]} for x in p}
    assert min(map(len, private.values())) >= 2

    def run(root, choose):
        paid, links, bits, order = {}, {}, {}, []
        pending = sites.copy()
        connectors, partners = set(), set()

        def finish(v):
            pending.remove(v)
            order.append(v)
            bits[v] = []
            for b in rows[v]:
                if b.isdisjoint(paid):
                    x = choose(b & p)
                    paid[x] = (v, len(bits[v]))
                    bits[v].append(sorted(b).index(x))

        finish(root)
        while True:
            untouched = {v for v in pending if footprints[v].isdisjoint(paid)}
            if not untouched:
                break
            x = p & set.union(*(footprints[v] for v in untouched))
            options = {v for v in pending-untouched if any(b & p <= x for b in rows[v])}
            assert options
            v = min(options)
            links[v] = paid[choose(footprints[v] & paid.keys())]
            connectors.add(v)
            before = len(paid)
            finish(v)
            point = choose(x & paid.keys())
            partner = choose({u for u in untouched if point in footprints[u]})
            links[partner] = paid[point]
            assert paid[point][0] == v
            partners.add(partner)
            finish(partner)
            assert len(paid)-before >= t+1
        h = len(order)
        assert len(p)-len(paid) <= len(rows)-2-(t+1)*(h-1)//2
        pairs = []
        for w in p-paid.keys():
            assert private[w] <= pending
            pairs.append(set(sorted(private[w])[:2]))
        held = max((s for s in powers(pending) if all(not e <= s for e in pairs)),
                   key=len)
        assert 3*len(held) >= len(rows)
        final = sorted(pending-held)
        for v in final:
            finish(v)
        assert set(paid) == p

        # Read only roles, counts, addresses and bits before exposing each list.
        decoded, exposed = [], {}

        def read(v):
            decoded.append(v)
            if v in links:
                assert exposed[links[v]] in footprints[v]
            used = 0
            for b in rows[v]:
                if b.isdisjoint(exposed.values()):
                    exposed[v, used] = sorted(b)[bits[v][used]]
                    used += 1
            assert used == len(bits[v])

        read(root)
        while connectors:
            v = min(u for u in connectors if links[u] in exposed)
            read(v)
            connectors.remove(v)
            partner, = [u for u in partners if links[u][0] == v]
            read(partner)
        for v in final:
            read(v)
        assert decoded == order and exposed == {address: w for w, address in paid.items()}
        return len(partners)

    return max(run(root, choose) for root in sites for choose in (min, max))


def cycle_control():
    starts = [0, 1, 3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15]
    rows = [[{(v+i) % 16} for i in range(5)] for v in starts]
    assert verify(rows) >= 2


def triangle_control():
    base = [{v} for v in range(5)]
    rows = [base]
    for a in (5, 8):
        rows += [base+[{a+i}, {a+(i+1) % 3}] for i in range(3)]
    rows.append(base+[{5, 6}, {8, 9}])
    verify(rows)
    for left in (5, 6):
        for right in (8, 9):
            paid = set(range(5)) | {left, right}
            assert all(b & paid for b in rows[7])
            for vertices, first in [({5, 6, 7}, 1), ({8, 9, 10}, 4)]:
                v, = [i for i in range(first, first+3)
                      if vertices-paid <= set.union(*rows[i])]
                paid |= set.union(*rows[v])
            assert all(b & paid for row in rows for b in row)
    # Without one external blocker a proper subset of sites can violate the price.
    rows[7] = base+[{8, 9}]
    paid = set(range(5)) | {8, 9, 10}
    covered = sum(all(b & paid for b in row) for row in rows)
    assert covered+4 > len(paid)


if __name__ == "__main__":
    cycle_control()
    triangle_control()
    verify([[{v} for v in range(5)]]*2)
    print("Paired replay, auxiliary triangles, missing witness and two-site case passed.")
