"""Exact checks for Minority.md. Run with Python 3.10+ and assertions enabled."""

from fractions import Fraction
from itertools import combinations
from math import comb


if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def small_links():
    """Check the local exclusions with a shortest odd cycle fixed.

    A shortest odd cycle is induced. Through order seven only an induced
    pentagon and up to two extras, or the whole seven-cycle, are possible.
    The latter loses its odd cycle on deleting any single edge.
    """
    seen = 0
    survivors = []
    for h in range(5, 8):
        cycle = [(i, (i+1) % 5) for i in range(5)]
        optional = [(a, b) for a, b in combinations(range(h), 2) if b >= 5]
        for mask in range(1 << len(optional)):
            edges = cycle + [e for i, e in enumerate(optional) if mask >> i & 1]
            adj = [set() for _ in range(h)]
            for a, b in edges:
                adj[a].add(b)
                adj[b].add(a)
            if min(map(len, adj)) < 2 or any(adj[a] & adj[b] for a, b in edges):
                continue
            seen += 1
            exceptions = set()
            for cut in range(1 << (h-1)):
                mono = [(a, b) for a, b in edges
                        if ((cut >> a) ^ (cut >> b)) & 1 == 0]
                if len(mono) == 1:
                    exceptions.add(mono[0])
            if len(exceptions) < 2:
                survivors.append((h, len(edges)))
    assert set(survivors) == {(7, 9)}
    print("Pentagon links checked", seen, "surviving (order, size)", set(survivors))


def link_ceiling(h):
    return 9 if h == 7 else (h-1)**2//4 + 1


def support_check():
    """Test the necessary degree conditions below 54 edges.

    At a centre of degree h the nonneighbours contain a triangle, so
    a neighbour of degree d has at least d+h+1-order neighbours in the
    link. On the other hand its minimum degree is at most 2*h/5.
    """
    for order in range(11, 16):
        # Nondecreasing degree sequences, with a budget for their sum.
        def profiles(rest, lo, budget):
            if rest == 0:
                yield ()
                return
            for d in range(lo, min(order-4, budget//rest)+1):
                for tail in profiles(rest-1, d, budget-d):
                    yield (d,) + tail

        for ds in profiles(order, 7, 106):
            if sum(ds) % 2:
                continue
            if sum(2*link_ceiling(h)-3*h for h in ds) < 0:
                continue
            h = ds[-1]
            lower = [d+h+1-order for d in ds[:h]]
            assert 5*min(lower) > 2*h or sum(lower) > 2*link_ceiling(h)
    print("Support degree tests exclude fewer than 54 marks")


def edge_floors():
    """Minimize the summed deletion cost for each possible degree sum."""
    tables = [[0]]
    for s in range(1, 6):
        prev = tables[-1]
        row = [0]
        # The final order tried has no allowable degree even at the cap.
        for z in range(1, len(prev)+s+2):
            costs = {d: d*d + prev[z-1-d]
                     for d in range(min(s, z-1)+1) if z-1-d < len(prev)}
            best = {0: 0}
            for _ in range(z):
                nxt = {}
                for total, val in best.items():
                    for d, cost in costs.items():
                        key = total+d
                        if key not in nxt or val+cost < nxt[key]:
                            nxt[key] = val+cost
                best = nxt
            possible = [t//2 for t, val in best.items() if t % 2 == 0 and 2*val <= z*t]
            if not possible:
                break
            row.append(min(possible))
        else:
            raise AssertionError("Expected an impossible order")
        tables.append(row)
    assert [len(row)-1 for row in tables] == [0, 2, 5, 8, 13, 18]
    return tables


def bound(s, b):
    if (s, b) == (5, 0):
        return 44
    return b + b*(2*s-b+1)//2 + comb(s-b+3, 3)-1


def projection(floors):
    maxima = []
    adjusted = []
    count = 0
    for h in range(7, 13):
        s = 12-h
        link_edges = link_ceiling(h)
        charge = 5*(2*link_edges-3*h)
        best = None
        for b in range(s+1):
            for ell in range(b, bound(s, b)+1):
                for z in range(b, min(ell+1, len(floors[s]))):
                    for H in range(5*h+1):
                        x = ((4*h-24)*z + 4*floors[s][z] + 2*b + s*H
                             - (s+1)*(s+2)*h)
                        base = 8 + 2*(25-h)*h + 4*(ell+z) + 3*h*b + H
                        u = base - Fraction(2*max(x, 0), s+4)
                        if best is None or u > best:
                            best = u
                        # Direct cross multiplication of the local bound.
                        assert (base+charge-520)*(s+4) < 2*max(0, x)
                        count += 1
        maxima.append(best)
        adjusted.append(best+charge)
        print("degree", h, "max U", best, "link adjustment", charge,
              "adjusted", best+charge)
    assert maxima == [Fraction(1594, 3), 502, Fraction(3292, 7),
                      Fraction(1322, 3), Fraction(2058, 5), 380]
    assert max(adjusted) == Fraction(1549, 3) < 8*65
    print("Integer rows checked", count, "order at most", max(adjusted)//8)


if __name__ == "__main__":
    small_links()
    support_check()
    projection(edge_floors())
