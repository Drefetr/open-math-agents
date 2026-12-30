"""Exact Guard section 1 test. Run with Python 3.10+ and assertions."""
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "JointRepair"))
from bare import GUARD
from check import independent, members, safe
from witnesses import mask

F, GROUPS, _ = GUARD
PACK = (mask(6), mask(0, 3), mask(12, 14))


def legal(g, D, rows):
    return all(not r & ~D and independent(g, r)
               and all(not r & rows[j] for j in members(F[i]))
               for i, r in enumerate(rows))


def conflicts(g, D, labels, guards):
    """Residual singleton and supported pair obligations."""
    force, pairs = 0, set()
    for i in labels:
        N = g[i] & D & ~guards[i]
        for x in members(N):
            if not g[i] & g[x]:
                force |= mask(x)
            for y in members(g[x] & N):
                if x < y and g[x] & g[y] & D:
                    pairs.add((x, y))
    for i, j in combinations(labels, 2):
        if g[i] & mask(j):
            force |= g[i] & g[j] & D & ~(guards[i] | guards[j])
    return force, frozenset(pairs)


def colour(g, rows, force, pairs):
    """Values 0..2 install one packet. Value 3 leaves a point uncovered."""
    residual = [0]*len(g)
    active = force
    for x, y in pairs:
        residual[x] |= mask(y)
        residual[y] |= mask(x)
        active |= mask(x, y)
    domains = {}
    for x in members(active):
        options = 0 if force & mask(x) else 8
        for c, packet in enumerate(PACK):
            if all(not g[x] & rows[i] and not F[i] & packet
                   and all(not rows[j] & mask(x) for j in members(F[i]))
                   for i in members(packet)):
                options |= mask(c)
        domains[x] = options

    def visit(todo):
        if not todo:
            return {}
        x = min(todo, key=lambda i: (todo[i].bit_count(), -residual[i].bit_count()))
        for c in members(todo[x]):
            nxt = todo.copy()
            del nxt[x]
            for y in members(residual[x] if c == 3 else g[x]):
                if y in nxt:
                    nxt[y] &= ~mask(c)
            result = visit(nxt)
            if result is not None:
                result[x] = c
                return result
        return None

    return visit(domains)


def enumerate_repairs(g, D, classes, core=0):
    """Yield every safe quartet with a witness or None. core is optional."""
    A, B, H, Q = classes
    V = (1 << len(g))-1
    assert (V ^ D).bit_count() == 15 and not D & 63
    assert sum(s.bit_count() for s in classes) == (A | B | H | Q).bit_count()
    rows = [sum(s for s, group in zip(classes, GROUPS) if mask(i) & group)
            for i in range(15)]
    assert legal(g, D, rows) and safe(g, V, 63)
    assert conflicts(g, D, range(6), [B | Q, A | H | Q, 0, 0, H, 0]) == (0, set())
    edges = frozenset((x, y) for x, y in combinations(members(core), 2)
                      if g[x] & mask(y))
    prune = bool(edges) and colour(g, rows, 0, edges) is None
    cache = {}
    for q in combinations(members(V ^ D), 4):
        if not safe(g, V, mask(*q)):
            continue
        key = conflicts(g, D, q, [0]*len(g))
        force, pairs = key
        if prune and edges <= pairs:
            yield q, None
            continue
        if key not in cache:
            cache[key] = colour(g, rows, force, pairs)
        sol = cache[key]
        if sol is None:
            yield q, None
            continue
        U = rows.copy()
        for x, c in sol.items():
            if c < 3:
                for i in members(PACK[c]):
                    U[i] |= mask(x)
        K = U[6] | (U[0] & U[3]) | (U[12] & U[14])
        assert legal(g, D, U)
        assert conflicts(g, D, q, [K]*len(g)) == (0, set())
        yield q, U
