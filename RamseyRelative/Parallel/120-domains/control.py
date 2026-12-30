"""Replay the linked control and audit deletions on the actual labels."""
from pathlib import Path
import sys
from itertools import combinations

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "JointRepair"))
from guard import build, run, members, mask, price
from paths import path

if not __debug__:
    raise RuntimeError("Enable assertions")


def edges(g, d):
    return {(a, b) for a, b in combinations(members(d), 2) if g[a] >> b & 1}


def triangles(g, d):
    return {(a, b, c) for a, b in edges(g, d)
            for c in members(g[a] & g[b] & d) if b < c}


def bare(g, d):
    return {(a, b) for a, b in edges(g, d) if not g[a] & g[b] & d}


def erase(g, batch):
    h = g.copy()
    for a, b in batch:
        h[a] ^= mask(b)
        h[b] ^= mask(a)
    return h


def main():
    run(21, True)
    g = build(21, True)[0]
    v = (1 << len(g)) - 1
    j = price(g, 2, 3, (mask(1), mask(4)))
    k = price(g, 4, 5, (mask(3), mask(0)))
    d = v & ~(j | k)
    assert d.bit_count() == 86
    for name, domain in [('j', v ^ j), ('k', v ^ k)]:
        lost = bare(g, domain) - bare(g, v)
        print(name, "lost marks", len(lost), "inside D", len(lost & edges(g, d)))
    links = [edges(g, d & g[r]) for r in (1, 0)]
    pool = set.union(*links)
    old = triangles(g, d)
    batch = pool.copy()
    while True:
        h = erase(g, batch)
        destroyed = old - triangles(h, d)
        blockers = bare(h, d) - pool
        bad = set()
        for t in destroyed:
            pairs = set(combinations(t, 2))
            if not pairs & blockers:
                bad.update(pairs & batch)
        if not bad:
            break
        batch -= bad
    assert batch == pool
    assert edges(h, d) == edges(g, d) - batch
    assert bare(g, v) & edges(g, d) <= bare(h, d)
    used = set()
    for t in destroyed:
        hits = set(combinations(t, 2)) & blockers
        assert hits
        used.update(hits)
    print("links", *map(len, links), "erased", len(batch),
          "destroyed triangles", len(destroyed), "bare blockers", sorted(used))
    for r, c in ((1, 2), (0, 5)):
        dom = g[r] & d
        forced = dom & g[c] | (mask(15) if r else 0)
        lengths = []
        for graph in (g, h):
            rows = [row & dom if mask(i) & dom else 0 for i, row in enumerate(graph)]
            supported = [sum(mask(b) for b in members(row) if graph[a] & graph[b] & d)
                         for a, row in enumerate(rows)]
            # Reverse traversal also allows erased root conflicts.
            reverse = [row | (g[i] & dom & ~graph[i]) if mask(i) & dom else 0
                       for i, row in enumerate(supported)]
            lengths.append(path(rows, reverse, forced))
        assert lengths == [3, 100]
        print("u" if r == 1 else "x", "shortest path 3 -> absent")


if __name__ == "__main__":
    main()
