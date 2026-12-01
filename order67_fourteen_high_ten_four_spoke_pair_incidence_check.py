"""Necessary low-incidence constraints for the exact low-deficit two-D residuals."""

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


def load(path):
    data = Path(path).read_bytes()
    return json.loads(data.decode("utf-16" if data.startswith(b"\xff\xfe") else "utf-8"))


def feasible(case, engine, omit_t_terminals=False, adjacent_p=False):
    b, c, adj, ord_, ell = (case[key] for key in ("b", "c", "adj", "ord", "ℓ"))
    h = tuple(row.bit_count() for row in adj)
    assert adj == ord_
    tens = [i for i in range(14) if b[i] == 10]
    assert len(tens) == 2 and [c[i] for i in tens] == ([4,5] if adjacent_p else [4,4])
    variable = [i for i in range(14) if ell[i] > c[i]]
    assert len(variable) == (2 if adjacent_p else 1)
    impure = variable[0]
    min_extra, max_extra = {}, {}
    if adjacent_p:
        assert adj[tens[0]] & 1 << tens[1]
        for i in variable:
            assert (b[i],c[i],ell[i]) == (8,5,7) and adj[tens[0]] & 1 << i
            min_extra[i], max_extra[i] = 2,2
    else:
        assert b[impure] == 7 and h[impure] <= 3
        min_extra[impure], max_extra[impure] = 0, min(ell[impure]-c[impure],5)
    spares = {}
    for mark in tens:
        support = bits(adj[mark])
        intrinsic = sum(14 - b[i] for i in support if i not in variable)
        excess = 8 + sum(max(0, (adj[i] & adj[mark]).bit_count() - 2)
                         for i in bits(ALL ^ (adj[mark] | 1 << mark)))
        spares[mark] = 5*(10-len(support))+sum(b[i] for i in support)-excess-63
        assert spares[mark] >= 0
        if adjacent_p and mark == tens[0]:
            # A pure U would cost six, the other U at least three, unless both
            # already contradict the budget by still larger intrinsic cost.
            assert set(variable) <= set(support)
            assert intrinsic + excess + 6 + 3 > 36
        if not adjacent_p:
            assert impure in support and spares[mark] == 0
            min_extra[impure] = max(min_extra[impure], 13 - h[impure] + intrinsic + excess - 36 - c[impure])
    ts = [i for i in range(14) if (b[i], c[i]) == (9, 6)]

    pool = IDPool()
    cnf = CNF()

    def counted(lits, bound, sense="equal", guard=None):
        if ((sense == "equal" and (bound < 0 or bound > len(lits)))
                or (sense == "upper" and bound < 0)
                or (sense == "lower" and bound > len(lits))):
            cnf.append([] if guard is None else [-guard])
            return
        if sense == "upper" and bound >= len(lits) or sense == "lower" and bound <= 0:
            return
        if not lits and bound == 0:
            return
        enc = {"equal": CardEnc.equals, "upper": CardEnc.atmost, "lower": CardEnc.atleast}[sense]
        clauses = enc(lits=lits, bound=bound, encoding=EncType.seqcounter, vpool=pool)
        for clause in clauses.clauses:
            cnf.append(clause if guard is None else [-guard, *clause])

    def independent(mask):
        return all(not adj[i] & mask for i in bits(mask))

    row_vars = []
    for ordinary in range(1, ALL + 1):
        if not independent(ordinary):
            continue
        extra = ordinary & sum(1 << i for i in variable)
        parts = []
        while True:
            parts.append(extra)
            if not extra:
                break
            extra = (extra-1) & ordinary & sum(1<<i for i in variable)
        masks = [ordinary^extra for extra in parts]
        for bare in masks:
            if any((bare & adj[mark]).bit_count() > 2+spares[mark] for mark in tens):
                continue
            cap = min([c[i] for i in bits(bare)] + [max_extra[i] for i in bits(ordinary^bare)])
            if cap <= 0:
                continue
            copies = [pool.id(("row", bare, ordinary, i)) for i in range(cap)]
            for i in range(1, cap):
                cnf.append([-copies[i], copies[i - 1]])
            row_vars.extend((j, bare, ordinary) for j in copies)

    counted([j for j, _, _ in row_vars], 53, "upper")
    for i in range(14):
        counted([j for j, bare, _ in row_vars if bare & 1 << i], c[i])
    for i in variable:
        extra_rows = [j for j, bare, ordinary in row_vars if (ordinary ^ bare) & 1 << i]
        counted(extra_rows, min_extra[i], "lower")
        counted(extra_rows, max_extra[i], "upper")

    for mark in tens:
        support = adj[mark]
        for j in bits(ALL ^ (support | 1 << mark)):
            old = (adj[j] & support).bit_count()
            counted([i for i, bare, _ in row_vars if bare & 1 << mark and bare & 1 << j],
                    max(0, 2 - old)+spares[mark], "upper")

    def constrain_single_dropped_low(mark, r, s, guard):
        pair = 1 << r | 1 << s
        candidates = [(j, ordinary) for j, bare, ordinary in row_vars
                      if bare & 1 << mark and ordinary & pair]
        counted([j for j, ordinary in candidates if ordinary & pair == pair], 1, guard=guard)
        for j, ordinary in candidates:
            if ordinary & pair != pair:
                cnf.append([-guard, -j])

    for mark in ([] if omit_t_terminals else ts):
        old = adj[mark]
        # A local bare nine with both grade tens could only have another
        # grade-nine anchor, which is pure here by the exact incidence caps.
        if (old & sum(1 << i for i in tens)).bit_count() == 2:
            other = [i for i in bits(old) if i not in tens]
            assert len(other) == 1
            assert b[other[0]] <= 8 or ell[other[0]] == c[other[0]]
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
    if adjacent_p:
        for mark in variable:
            old = adj[mark]
            assert [b[i] for i in bits(old)].count(9) == 2 and old & 1 << tens[0]
            assert all(ell[i] == c[i] for i in bits(old))
            modes = []
            for r,s in combinations(bits(ALL ^ (old|1<<mark)),2):
                support = old|1<<r|1<<s
                if not independent(support):
                    continue
                pair = 1<<r|1<<s
                before = 25 + sum(b[i] for i in bits(support))
                for lost_original in (True,False):
                    retained = 4 if lost_original else 5
                    sigma = sum(max(0,2-(adj[i]&support).bit_count()) for i in bits(ALL^(support|1<<mark)))
                    defect = sum(7-c[i] for i in bits(support))
                    excess = 7-int(lost_original)-1 + sum(max(0,(adj[i]&support).bit_count()-2)
                        for i in bits(ALL^(support|1<<mark)))
                    spare = before-excess-63
                    if spare<0 or sigma+defect>15-retained:
                        continue
                    opt = pool.id(("u-terminal",mark,r,s,lost_original))
                    modes.append((opt,pair,lost_original))
                    if lost_original:
                        constrain_single_dropped_low(mark,r,s,opt)
                    else:
                        for j,bare,ordinary in row_vars:
                            if bare&1<<mark and ordinary&pair:
                                cnf.append([-opt,-j])
                    for j in bits(ALL^(support|1<<mark)):
                        cross=(adj[j]&support).bit_count()
                        counted([i for i,bare,_ in row_vars if bare&1<<mark and bare&1<<j],
                            int(lost_original)+max(0,2-cross)+spare,"upper",opt)
            for j,bare,ordinary in row_vars:
                if (ordinary^bare)&1<<mark:
                    possible=[o for o,pair,lost in modes if not (ordinary&pair) if lost]
                    possible += [o for o,pair,lost in modes if not lost and ordinary&pair==pair]
                    cnf.append([-j,*possible])
    with Solver(name=engine, bootstrap_with=cnf.clauses) as solver:
        return solver.solve(), len(row_vars), pool.top, len(cnf.clauses)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", nargs="+")
    parser.add_argument("--solver", default="cadical195")
    parser.add_argument("--omit-t-terminals", action="store_true")
    parser.add_argument("--adjacent-p", action="store_true")
    args = parser.parse_args()
    passed = 0
    total = 0
    for path in args.files:
        data = load(path)
        assert len(data["details"]) == data["stats"]["survivors"]
        for index, case in enumerate(data["details"]):
            result = feasible(case, args.solver, args.omit_t_terminals, args.adjacent_p)
            print(Path(path).name, index, *result, flush=True)
            passed += result[0]
            total += 1
    print("Feasible low-incidence tables", passed, "of", total)
    return int(passed > 0 and not args.omit_t_terminals)


if __name__ == "__main__":
    raise SystemExit(main())
