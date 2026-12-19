"""Regenerate the 8/9 input with the tests of Population16.py.

Labels and forcing paths are retained for the reverse-incidence check.
"""

import sys
from pathlib import Path

sys.path.insert(
    0, str(Path(__file__).resolve().parents[2] / "simultaneous_selection" / "transition")
)
from No13 import P, forcing_paths, forbidden

if not __debug__:
    raise RuntimeError("Enable assertions")


def build(g, opp):
    d = len(g)
    t = sum(map(len, g)) // 2
    candidates = []
    for w in range(1 << d):
        m = set(P.bits(w))
        if any(
            i not in m and (len(N) > 4 or d == 8 and (len(N) > 3 or len(N - m) > 1))
            for i, N in enumerate(g)
        ):
            continue
        lab = {i: (len(N), len(N & m)) for i, N in enumerate(g) if (i in m) == (d == 8)}
        s = (
            488
            + 1680 * (d - 8)
            - 104 * t
            + (1 if d == 8 else -1) * sum(P.PRICE[p][j] for p, j in lab.values())
        )
        if s < 0:
            continue
        bad = {i for i, z in lab.items() if z in forbidden}
        if d == 9 and bad:
            continue
        must = bad if d == 8 else {i for i, N in enumerate(g) if len(N) == 5}
        candidates.append((m, s, must))
    for x, Y in enumerate(g):
        for y in Y:
            if y > x and any(not {x, y} & v[0] for v in candidates) and P.impossible(g, x, y):
                candidates = [v for v in candidates if {x, y} & v[0]]
    if not candidates:
        return
    edges, blocked = P.blocked(g)
    groups = {(x, y): P.pair_blocks(g, edges, blocked, x, y) for x, y in edges}
    seen = {}
    for m, s, must in candidates:
        key = tuple((x, y) for x, y in edges if not m & {x, y})
        if key not in seen:
            D = set(blocked)
            while D:
                old = len(D)
                for x, y in key:
                    P.sieve(D, *groups[x, y])
                if old == len(D):
                    break
            seen[key] = list(forcing_paths(edges, D)) if D else None
        if seen[key] == None or any(
            i not in m and len(N) == 4 and not P.obstruction(4, set(P.families(g, i, 4)), opp)
            for i, N in enumerate(g)
        ):
            continue
        yield m, s, must, seen[key]


def bit(m):
    return sum(1 << i for i in m)


def main(target):
    P.L = P.links()
    assert [len(g) for g in P.L[:68]] == [8] * 7 + [9] * 61
    opposite = P.allroot(P.L[:7], 4)
    with open(target, "w", newline="") as out:
        for g in P.L[:68]:
            for m, s, must, paths in build(g, opposite):
                print(
                    len(g),
                    *map(bit, g),
                    bit(m),
                    s,
                    bit(must),
                    len(paths),
                    *map(bit, paths),
                    file=out
                )


if __name__ == "__main__":
    main(sys.argv[1])
