"""Finite regression checks for ExteriorAnchors, standard library only."""
from record_splits import conflicts, e, pairs, rank, safe, subsets


def install(v, g, opened, rows, labels):
    old = v-opened
    output = {p for p in g if p <= old}
    left, right = labels
    added = {e(x, y) for x in left for y in right}
    for row, side in zip(rows, labels):
        for x, packet in side.items():
            keep = {y for y in row if all(e(y, z) not in g for z in packet)}
            added.update(e(x, y) for y in keep | packet)
    new = conflicts(old | set(left) | set(right), output | added)
    assert new == conflicts(old, output) | added
    return new


def gain(m, k):
    a, b, d = [set(range(i*m, (i+1)*m)) for i in range(3)]
    blocks = [{x, x+m, x+2*m} for x in a]
    paths = [set(range(x, x+4)) for x in range(3*m, 7*m+12, 4)]
    ends = {x for p in paths for x in (min(p), max(p))}
    g = {p for block in blocks for p in pairs(block)}
    g |= {e(x, x+1) for p in paths for x in p if x != max(p)}
    off = 7*m+12
    groups = [set(range(off+i*(m+1), off+(i+1)*(m+1))) for i in range(3)]
    groups[-1].remove(max(groups[-1]))
    for group, col in zip(groups, (a, b, d)):
        g |= {e(x, y) for x in group for y in ends | col}
    v = set().union(*groups, *paths, *blocks)
    opened = set(sorted(d)[:k])
    sites = list(range(len(v), len(v)+2*k))
    lab = dict(zip(sites, ({x} for x in sorted(groups[-1]))))
    sides = [{x: lab[x] for x in part} for part in (sites[:k], sites[k:])]
    bad = install(v, g, opened, (a, b), sides)
    assert len((v-opened) | set(sites)) == len(v)+k
    ext = set.union(*groups)
    # For each fixed site subset the remaining twins within each
    # group can all be taken if the group is occupied.
    best = 0
    for side in sides:
        for take in subsets(side):
            for mask in range(8):
                fixed = set(take)
                for i, group in enumerate(groups):
                    if mask & (1 << i):
                        fixed |= {z for z in group if safe(take | {z}, bad)}
                assert safe(fixed, bad)
                allowed = {x for x in v-opened-ext if safe(fixed | {x}, bad)}
                rem = {p-fixed for p in bad if p <= allowed | fixed}
                assert all(any(p <= block for block in blocks+paths) for p in rem)
                val = len(fixed)+sum(rank(block & allowed, {p for p in rem if p <= block})
                                     for block in blocks+paths)
                assert val <= 4*m+6
                best = max(best, val)
    assert best == 4*m+6
    return best


def batches():
    k, r, q, degree = 5, 2, 3, 2
    # M(3) <= 9 by elementary recursion.
    h = 9+2*k+r+2*r*q*(degree+1)+1
    a, b = {-1, -2}, {-3, -4}
    halves = [set(range(j*4*h, (j+1)*4*h)) for j in range(2)]
    targets = [{x for half in halves for x in half if x % 4 != i}
               for i in range(q)]
    v = a | b | set.union(*halves)
    g = {e(x, x+1) for x in v-a-b if x % 2 == 0}
    g |= {e(x, -1-x % 4) for x in v-a-b}
    # Keep each target safe by giving each matching edge its own tip.
    for x in sorted(v-a-b):
        if x % 2 == 0:
            z = max(v)+1
            v.add(z)
            g |= {e(x, z), e(x+1, z)}
    bad = conflicts(v, g)
    assert all(safe(t, bad) for t in targets)
    adj = {x: set() for x in v}
    for x, y in g:
        adj[x].add(y)
        adj[y].add(x)
    labels = []
    for row, half in zip((a, b), halves):
        side = {}
        used = [set() for t in targets]
        for start in range(0, k, r):
            size = min(r, k-start)
            packet = set()
            for i in reversed(range(q)):
                prior = (a | b).union(*targets[:i])
                avail = {x for x in targets[i] & half if len(adj[x] & prior) <= degree}
                assert len(avail) >= h
                avail -= used[i] | packet | set().union(*(adj[x] for x in packet))
                chosen = set()
                while len(chosen) < size+r:
                    x = min(avail)
                    chosen.add(x)
                    avail -= adj[x] | {x}
                used[i].update(chosen)
                packet.update(chosen)
            assert not set(pairs(packet)) & g
            for _ in range(size):
                side[max(v)+1+k*len(labels)+len(side)] = packet
        labels.append(side)
        for j in subsets(side):
            if not j:
                continue
            y = set.union(*(side[x] for x in j))
            loss = row.intersection(*(set.union(*(adj[z] for z in side[x])) for x in j))
            assert len(loss) <= 2*r*q*degree
            assert all(len(t & y) >= len(j)+r for t in targets)
    install(v, g, set(), (a, b), labels)
    print("overlapping targets and nonempty site choices", q, 2*(2**k-1))


def extensions():
    v = set(range(10))
    g = {e(i, i+1) for i in range(0, 8, 2)}
    g |= {e(0, 8), e(1, 8), e(2, 9), e(3, 9)}
    bad = conflicts(v, g)
    cap = rank(v, bad)
    selections = [s for s in subsets(v) if safe(s, bad)]
    maximal = [s for s in selections if all(not safe(s | {x}, bad) for x in v-s)]
    count = 0
    for s in maximal:
        for old in subsets(s):
            j = cap-len(old)+1
            for target in maximal:
                r = len(target-old)-j
                if r >= 1:
                    assert len(target-s) >= 1+r+cap-len(s)
                    assert len(s-target) >= 1+r+cap-len(target)
                    count += 1
    assert count
    print("extension inequalities", count)


if __name__ == "__main__":
    batches()
    extensions()
    for m in (2, 5, 8):
        print("m, output ranks", m, [gain(m, k) for k in range(1, m//2+1)])
