"""Generate the all-eight triangle family. Runs local checks before export."""
import json
import sys
from itertools import product
from pathlib import Path

from check import CUT, MASKS, SHORES, bits, free, graph, mask, nbr, require

F_SIZE = 120
LINK = range(2, 6)
DIRECT = CUT + ((0, 4),)


def partner(d, sign):
    """The missing link partner on this sign."""
    return (4 if d < 4 else 2) + ((d & 1) ^ sign)


def family(t):
    require(t >= 1, "positive number of pairs")
    size = 6
    edges = {}

    def new():
        nonlocal size
        size += 1
        return size - 1

    def edge(i, j, colour=-1):
        e = min(i, j), max(i, j)
        require(i != j and e not in edges, "duplicate or loop")
        edges[e] = colour

    edge(0, 1)
    for i in LINK:
        edge(0, i, int(i >= 4))
    for i, j in product(*SHORES):
        edge(i, j, 1 ^ (i & 1) ^ (j & 1))
    q = new(), new()
    edge(*q)

    # Two copies of the core from 15 section 2 on each shore.
    cores = [[], []]
    chosen = [[set(), set()] for _ in SHORES]
    for side in range(2):
        a, c = SHORES[side], SHORES[1 - side]
        for _ in range(2):
            h = {}
            for s, i, j in product(range(2), range(2), range(4)):
                v = h[s, i, j] = new()
                cores[side].append(v)
                chosen[side][s].add(v)
                edge(v, a[i], s)
                if j < 2:
                    edge(v, c[j], i ^ j)
                    if i:
                        edge(v, h[s, 0, j], 1 - s)
            for i, j in product(range(2), range(4)):
                edge(h[0, i, j], h[1, 1 - i, 1 - j if j < 2 else j])
                for k in range(4):
                    if max(j, k) < 2:
                        continue
                    v = new()
                    cores[side].append(v)
                    for keep in chosen[side]:
                        keep.add(v)
                    edge(v, a[1 - i])
                    edge(h[0, i, j], h[1, i, k], 0)
                    edge(v, h[0, i, j], 1)
                    edge(v, h[1, i, k], 0)

    ends = [[new() for _ in range(t)] for _ in range(2)]
    for u, v in zip(*ends):
        edge(u, v)
    banks = {}
    for i, d, s in product(range(2), LINK, range(2)):
        a = partner(d, s)
        x, y = banks[i, d, s] = new(), new()
        edge(x, a, s)
        edge(x, d, s)
        edge(y, a ^ 1, 1 - s)
        edge(y, d, 1 - s)
        edge(x, y, 1 - s)
        for u in ends[i]:
            edge(u, x, s)
            edge(u, y, s)
    edge(q[0], banks[0, 2, 0][0])

    pools = {i: [new() for _ in range(F_SIZE)] for i in LINK}
    for i, labels in pools.items():
        for u in labels:
            edge(u, i)
    reserve = {i: pools[i][:7] for i in LINK}
    holes = set(product(reserve[2] + reserve[3], reserve[4] + reserve[5]))
    assigned = {}

    def attach(u, side):
        i = next(i for i in SHORES[side] if (i, u) not in edges)
        f = pools[i][7 + sum(r in pools[i] for r in assigned)]
        require(f not in assigned, "slot already used")
        assigned[f] = u
        edge(u, f)
        return f

    for side in range(2):
        for u in cores[side]:
            attach(u, 1 - side)
    for x, y in banks.values():
        for u in (x, y):
            holes.add((attach(u, 0), attach(u, 1)))
    for u, v in product(pools[2] + pools[3], pools[4] + pools[5]):
        if (u, v) not in holes:
            edge(u, v)
    data = dict(n=size, cap=2 * F_SIZE + 66 + t, root=0, terminal=list(range(size)),
                edges=sorted(edges), sign=[(*e, s) for e, s in sorted(edges.items()) if s >= 0])
    return data, q, cores, chosen, ends, banks, pools, reserve, assigned


def check(t):
    data, q, cores, chosen, ends, banks, pools, free_pool, assigned = family(t)
    n, b = data["n"], data["cap"] - 1
    P = (1 << n) - 64
    sig = {(u, v): s for u, v, s in data["sign"]}
    g = graph(n, data["edges"])
    tri = 0
    for u, v in data["edges"]:
        common = g[u] & g[v]
        require(bool(common) == ((u, v) in sig) and free(g, common), "marking or K4")
        for w in bits(common):
            if v < w:
                require({sig[u, v], sig[u, w], sig[v, w]} == {0, 1}, "split")
                tri += 1
    hs = [graph(n, [e for e in data["edges"] if sig.get(e, s) == s]) for s in range(2)]
    count = 0
    for s, H in enumerate(hs):
        other = hs[1 - s]
        J = [r & P if i >= 6 else 0 for i, r in enumerate(H)]
        bar = [r & P if i >= 6 else 0 for i, r in enumerate(other)]
        require(all(free(H, r) for r in H), "side triangle")
        reached = 1 << 6
        while (expanded := reached | nbr(J, reached)) != reached:
            reached = expanded
        require(reached == P, "disconnected exterior")
        covered = 0
        for side, (i, j) in enumerate(SHORES):
            F = pools[i] + pools[j]
            base = mask(F + list(chosen[side][s]))
            require(len([u for u in F if u in assigned]) == 112, "outside slots")
            for bank, neutral in product(ends, q):
                top = base | mask(bank) | (1 << neutral)
                require(free(J, top) and top.bit_count() == b, "top")
                require(top & ~(H[i] | H[j]) == mask(bank) | (1 << neutral), "projection")
                covered |= top
            for f in F:
                if f in assigned:
                    u = assigned[f]
                    bank = ends[1] if g[u] & mask(ends[0]) else ends[0]
                    top = (base ^ (1 << f)) | mask(bank) | (1 << q[1]) | (1 << u)
                    require(free(J, top) and top.bit_count() == b, "substitution top")
                    covered |= top
        require(covered == P, "label off all tops")
        for d in LINK:
            a = partner(d, s)
            A, Z, D = (H[i] & P for i in (a, a ^ 1, d))
            X = D & A
            Xbar = other[d] & other[a ^ 1] & P
            v0 = (D & ~A) | (X & nbr(bar, other[d] & P & ~other[a ^ 1]))
            for i, bank in enumerate(ends):
                x, y = banks[i, d, s]
                require(X >> x & 1 and Xbar >> y & 1 and bar[x] >> y & 1, "witness class")
                slot = 0 if a < 4 else 1
                old = pools[SHORES[slot][0]] + pools[SHORES[slot][1]]
                left = [f for f in old if assigned.get(f) not in (x, y)]
                top = mask(left + list(chosen[slot][s]) + ends[1-i] + [x, y, q[1]])
                require(free(J, top) and top.bit_count() == b, "joint witness top")
                for u in bank:
                    require(not (A | Z | v0 | nbr(J, v0)) >> u & 1 and
                            J[u] >> x & 1 and J[u] >> y & 1, "triangle or exclusion")
                    count += 1

            def select(links, positions):
                return mask(free_pool[l][p] for l in links for p in positions)

            k = select(LINK, (0, 1, 2))
            v = select((a, d), (3, 4))
            for direct in (False, True):
                rows = ([A, 1 << q[0], Z, k, 1 << q[1], k, select(LINK, (3, 4))]
                        if direct else [A, 0, Z, k, v, k, 0])
                site = graph(7, DIRECT if direct else CUT)
                require(all(free(J, r) for r in rows) and
                        all(not rows[i] & rows[j] for i, j in (DIRECT if direct else CUT)),
                        "row checks")
                for sites in MASKS:
                    if sites.bit_count() < 2 or not free(site, sites):
                        continue
                    if (sites & 5).bit_count() >= sites.bit_count() - 1:
                        continue  # old anchor or shore guarantee
                    hit = nbr(rows, sites)
                    for shore in SHORES:
                        reserve = mask(free_pool[shore[0]] + free_pool[shore[1]])
                        # A top also takes a compulsory q endpoint.
                        require((hit & reserve).bit_count() >= sites.bit_count() - 1 or
                                (sites.bit_count() == 2 and hit & mask(q) == mask(q)),
                                "rank guarantee")
    print("pairs", t, "order", n, "cap", b + 1, "triangles", tri,
          "exceptional incidences", count, "active per sign", P.bit_count())
    return data


if __name__ == "__main__":
    if len(sys.argv) == 1:
        for t in (1, 4, 32):
            check(t)
    else:
        result = check(int(sys.argv[1]))
        with Path(sys.argv[2]).open("x") as out:
            json.dump(result, out, separators=(",", ":"))
            out.write("\n")
