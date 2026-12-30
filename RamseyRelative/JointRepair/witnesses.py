"""One graph with all six supported conflicts and all three opposite tips.

The example has the local row properties. It is not assumed extremal.
Run with Python 3.10+ and assertions enabled.
"""
from collections import Counter
from itertools import combinations

from check import edge, independent, members, safe, subsets
from private import ALL, GROUPS, NEIGHBOURS, independence, restored

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def mask(*vertices):
    return sum(1 << x for x in vertices)


def roots(i):
    return [(2*i+j) % 6 for j in range(6)]


def make():
    g = [0]*31
    for j in range(6):
        edge(g, j, (j+1) % 6)
        edge(g, j, 6)
    for i in range(3):
        x, u, y, v, w, l = roots(i)
        for j, extras in enumerate(((y,), (l,), (y, l), (v, w))):
            p = 7 + 4*i+j
            for a in (x,u)+extras:
                edge(g,p,a)
        for j, r in enumerate((x,u)):
            p, z, t = 7+4*i+j, 19+2*i+j, 25+2*i+j
            for a in (r,v,w,p,t):
                edge(g,z,a)
            edge(g,p,t)
    return g


def audit(g, domain):
    marks = 0
    for i,j in combinations(members(domain),2):
        if g[i] >> j & 1:
            tips = g[i] & g[j] & domain
            assert independent(g,tips)  # K4 test
            marks += int(bool(tips))
    return marks


def full_row(g,i):
    x,u,y,v,w,l = roots(i)
    tips = g[x] & g[u]
    assert tips == (64 | (15 << (7+4*i)))
    row = tips | mask(x,u,y,l)
    assert row.bit_count() == 9
    for a, b, cover in ((x,u,l), (u,x,y)):
        assert all(g[z] & g[a] for z in members(g[a]))
        outside = g[a] & ~(g[b] | (1 << b))
        # A nonempty link remaining after the compulsory labels needs
        # at least one vertex. The indicated singleton covers it.
        assert not independent(g,outside)
        assert independent(g,outside & ~(1 << cover))
    return row


def run():
    g = make()
    V = (1 << len(g))-1
    M = audit(g,V)
    assert safe(g,V,63)
    rows = [full_row(g,i) for i in range(3)]
    small = V & ~(rows[0] | rows[1] | rows[2])
    assert small.bit_count() == 12
    total = 0
    for i in range(3):
        x,u,y,v,w,l = roots(i)
        D = V & ~(rows[(i+1)%3] | rows[(i+2)%3])
        assert D.bit_count() == 16 and small & ~D == 0
        assert [(a,b) for a in (y,v) for b in (w,l)
                if (g[a] >> b & 1) and g[a] & g[b] & D] == [(v,w)]
        assert (g[v] & g[w]).bit_count() == 8
        H = g[v] & g[w] & D
        Q = g[x] & g[u] & D & ~H
        A = g[u] & D & ~(H|Q)
        B = g[x] & D & ~(H|Q)
        classes = [A,B,H,Q]
        assert (D & ~small & H).bit_count() == 1
        for j,r in enumerate((x,u)):
            p,z,t = 7+4*i+j,19+2*i+j,25+2*i+j
            assert g[p] & g[z] & (1 << r)
            assert g[p] & g[z] & small & (1 << t)
            assert g[p] & H & (1 << z)
        assert all(independent(g,c) for c in classes)
        assert all(not a&b for a,b in combinations(classes,2))
        # Place sites on the paid labels, retaining all old exterior edges.
        labels = list(members(V ^ D))
        out = [n & D if D >> a & 1 else 0 for a,n in enumerate(g)]
        for a, label in enumerate(labels):
            for b in members(NEIGHBOURS[a]):
                edge(out,label,labels[b])
            for group,old in zip(GROUPS,classes):
                if group >> a & 1:
                    for b in members(old):
                        edge(out,label,b)
        m = audit(out,V)
        assert m == audit(g,D) < M
        # Check the actual restoration for each possible exterior selection.
        seen = Counter()
        for E in subsets(D):
            if not safe(out,V,E):
                continue
            assert safe(g,D,E)
            hit = sum(1 << j for j,c in enumerate(classes) if c & E)
            banned = sum(GROUPS[j] for j in members(hit))
            pay = mask(y,l)
            if E & H:
                if E & Q or (E & A and E & B):
                    pay |= 1 << w
                else:
                    r = x if E & A else u
                    pay |= mask(r, w if g[r] >> v & 1 else v)
            else:
                pay |= mask(v,w)
                if not E & Q:
                    if not E & A:
                        pay |= 1 << u
                    if not E & B:
                        pay |= 1 << x
            assert safe(g,V,E | pay)
            assert pay.bit_count() == restored(hit) >= independence(ALL & ~banned)
            seen[hit] += 1
        assert set(seen) == set(range(16))
        total += seen.total()
        print("pair", (x,u), "labels", len(g), "marks", M, "to", m,
              "patterns", len(seen), "selections", seen.total())
    print("Three simultaneous orientations checked", total)


if __name__ == "__main__":
    run()
