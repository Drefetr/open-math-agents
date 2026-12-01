"""Necessary low-incidence screen on the exact g=0, extra-low-X residues."""

import argparse
import json
from itertools import combinations
from pathlib import Path

from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Solver


ALL = (1 << 14) - 1


def bits(mask):
    return [i for i in range(14) if mask & 1 << i]


def read(path):
    data = Path(path).read_bytes()
    return json.loads(data.decode("utf-16" if data.startswith(b"\xff\xfe") else "utf-8"))


def pure_high_graph_needed(row):
    """Exclude ordinary U--X edges by the common T mark and private slots."""
    b, c, bare, ordinary = (row[key] for key in ("b", "c", "adj", "ord"))
    p, q = [i for i in range(14) if (b[i], c[i]) == (10, 4)]
    xs = sum(1 << i for i in range(14) if (b[i], c[i]) == (8, 6))
    ts = sum(1 << i for i in range(14) if (b[i], c[i]) == (9, 6))
    u = next(i for i in range(14) if (b[i], c[i]) == (8, 5))
    common = bare[p] & bare[q]
    assert common & xs == xs and (common & ts).bit_count() == 1
    outside = ALL ^ (bare[p] | bare[q] | 1 << p | 1 << q)
    assert outside.bit_count() == 3 and outside & 1 << u
    assert all(not ordinary[i] & outside for i in bits(outside))
    assert bare[u] & (bare[p] | bare[q]) == bare[u] and bare[u].bit_count() == 3
    extras = ordinary[u] ^ bare[u]
    assert extras & ~xs == 0
    for i in range(14):
        expected = extras if i == u else (1 << u if extras & 1 << i else 0)
        assert ordinary[i] ^ bare[i] == expected

    # The two X slots have at most one missing place in either star.
    # An extra high shared by both X is private to neither.
    if extras.bit_count() == 2:
        return False
    if extras:
        # The star with at least two U crossings gains one excess and
        # loses one private place at the X adjacent to U.
        assert any((bare[u] & bare[mark]).bit_count() >= 2 for mark in (p, q))
        return False
    return True


def feasible(row, engine, omit_t_terminals=False):
    b, c, adj, ell = (row[key] for key in ("b", "c", "adj", "ℓ"))
    p, q = [i for i in range(14) if (b[i], c[i]) == (10, 4)]
    x, y = [i for i in range(14) if (b[i], c[i]) == (8, 6)]
    ts = [i for i in range(14) if (b[i], c[i]) == (9, 6)]
    u = next(i for i in range(14) if (b[i], c[i]) == (8, 5))
    a, d = [i for i in ts if not (adj[p] | adj[q]) & 1 << i]
    assert row["ord"] == adj and row["xMate"] == 0 and len(ts) == 9
    assert not adj[p] & (1 << q)
    assert all((adj[i] & ((1 << x) | (1 << y))).bit_count() == 2 for i in (p, q))
    assert (adj[p] & adj[q]).bit_count() == 3
    assert all(sorted((b[i], c[i]) for i in bits(adj[j])) == [(8, 6)] * 2 + [(9, 6)] * 4
               for j in (p, q))
    pure = sum(1 << i for i in [p, q, *ts])
    xs = (1 << x) | (1 << y)
    extras_forbidden_at = (1 << p) | (1 << q) | (1 << a) | (1 << d)

    def independent(mask):
        return all(not adj[i] & mask for i in bits(mask))

    pool = IDPool()
    cnf = CNF()

    def counted(lits, bound, sense="equal", guard=None):
        if ((sense == "equal" and (bound < 0 or bound > len(lits)))
                or (sense == "upper" and bound < 0)):
            cnf.append([] if guard is None else [-guard])
            return
        if sense == "upper" and bound >= len(lits):
            return
        if not lits and bound == 0:
            return
        enc = CardEnc.equals if sense == "equal" else CardEnc.atmost
        clauses = enc(lits=lits, bound=bound, encoding=EncType.seqcounter, vpool=pool)
        for clause in clauses.clauses:
            cnf.append(clause if guard is None else [-guard, *clause])

    row_vars = []
    for ordinary in range(1, ALL + 1):
        if not independent(ordinary):
            continue
        possible_extra = ordinary & ~pure
        nonbare = possible_extra
        while True:
            bare = ordinary ^ nonbare
            if (bare & adj[p]).bit_count() <= 2 and (bare & adj[q]).bit_count() <= 2:
                if not ((nonbare & xs) and (ordinary & extras_forbidden_at or (ordinary & xs).bit_count() > 1)):
                    cap = min([c[i] for i in bits(bare)] + [
                        2 if i in (x, y) else ell[i] - c[i] for i in bits(nonbare)])
                    if cap >= 1:
                        copies = [pool.id(("row", bare, ordinary, i)) for i in range(cap)]
                        for i in range(1, cap):
                            cnf.append([-copies[i], copies[i - 1]])
                        row_vars.extend((j, bare, ordinary) for j in copies)
            if nonbare == 0:
                break
            nonbare = (nonbare - 1) & possible_extra

    counted([j for j, _, _ in row_vars], 53, "upper")
    for i in range(14):
        counted([j for j, bare, _ in row_vars if bare & 1 << i], c[i])
        counted([j for j, bare, ordinary in row_vars if (ordinary ^ bare) & 1 << i],
                2 if i in (x, y) else ell[i] - c[i], "upper" if i == u else "equal")
    for mark in (p, q):
        support = adj[mark]
        for j in bits(ALL ^ (support | 1 << mark)):
            old = (adj[j] & support).bit_count()
            counted([i for i, bare, _ in row_vars if bare & 1 << mark and bare & 1 << j],
                    max(0, 2 - old), "upper")
        select_x = pool.id(("private-pair", mark))
        for i, sign in [(x, select_x), (y, -select_x)]:
            for j, bare, ordinary in row_vars:
                if (ordinary ^ bare) & 1 << i and ordinary & (support ^ 1 << i):
                    cnf.append([-sign, -j])

    def constrain_single_dropped_low(mark, r, s, guard=None):
        pair = 1 << r | 1 << s
        candidates = [(j, ordinary) for j, bare, ordinary in row_vars
                      if bare & 1 << mark and ordinary & pair]
        counted([j for j, ordinary in candidates if ordinary & pair == pair], 1, guard=guard)
        for j, ordinary in candidates:
            if ordinary & pair != pair:
                cnf.append([-j] if guard is None else [-guard, -j])

    for mark in (x, y):
        constrain_single_dropped_low(mark, a, d)

    for mark in ([] if omit_t_terminals else ts):
        old = adj[mark]
        options = []
        for r, s in combinations(bits(ALL ^ (old | 1 << mark)), 2):
            support = old | 1 << r | 1 << s
            if not independent(support):
                continue
            before = 25 + sum(b[i] for i in bits(support))
            sigma = sum(max(0, 2 - (adj[i] & support).bit_count())
                        for i in bits(ALL ^ (support | 1 << mark)))
            defect = sum(7 - c[i] for i in bits(support))
            bare_excess = 6 + sum(max(0, (adj[i] & support).bit_count() - 2)
                                  for i in bits(ALL ^ (support | 1 << mark)))
            if before - bare_excess < 63 or sigma + defect > 10:
                continue
            option = pool.id(("terminal", mark, r, s))
            options.append(option)
            constrain_single_dropped_low(mark, r, s, option)
            spare = before - bare_excess - 63
            for j in bits(ALL ^ (support | 1 << mark)):
                crossing = (adj[j] & support).bit_count()
                counted([i for i, bare, _ in row_vars if bare & 1 << mark and bare & 1 << j],
                        1 + max(0, 2 - crossing) + spare, "upper", option)
        counted(options, 1)

    with Solver(name=engine, bootstrap_with=cnf.clauses) as solver:
        return solver.solve(), len(row_vars), pool.top, len(cnf.clauses)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rows")
    parser.add_argument("--solver", default="cadical195")
    parser.add_argument("--omit-t-terminals", action="store_true")
    args = parser.parse_args()
    data = read(args.rows)
    assert len(data["details"]) == data["stats"]["survivors"] == 32
    table_rows = [row for row in data["details"] if pure_high_graph_needed(row)]
    assert len(table_rows) == 8
    print("Rows after ordinary high-edge exclusion", len(table_rows), flush=True)
    survivors = 0
    for index, row in enumerate(table_rows):
        result = feasible(row, args.solver, args.omit_t_terminals)
        print(index, *result, flush=True)
        survivors += result[0]
    print("Feasible low-incidence tables", survivors)
    return int(survivors > 0 and not args.omit_t_terminals)


if __name__ == "__main__":
    raise SystemExit(main())
