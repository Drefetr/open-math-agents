"""Replay the high-graph exclusions for the remaining six-spoke degree-nine hubs."""

from argparse import ArgumentParser
from itertools import combinations

from pysat.card import CardEnc
from pysat.formula import CNF, IDPool
from pysat.solvers import Solver


A = (9, 6)
Y = (9, 5)
Z = (8, 5)
TYPES = tuple((b, c) for b in range(6, 10) for c in range(7))
ANCHOR_TYPES = (A, Y, (9, 4), (9, 3), (8, 6), Z, (8, 4), (8, 3))


def shape_edges(shape):
    result = set()
    offset = 0
    for component in shape.split(','):
        size = int(component.rstrip('c'))
        if size <= 0 or (component.endswith('c') and size < 4):
            raise ValueError('Invalid degree-two component')
        result |= {(i, i + 1) for i in range(offset, offset + size - 1)}
        if component.endswith('c'):
            result.add((offset, offset + size - 1))
        offset += size
    return offset, result


def all_shapes(n):
    kinds = [(size, cyclic) for size in range(1, n + 1)
             for cyclic in ((False, True) if size >= 4 else (False,))]

    def visit(left, minimum, chosen):
        if left == 0:
            yield ','.join(str(size) + ('c' if cyclic else '') for size, cyclic in chosen)
            return
        for i, (size, cyclic) in enumerate(kinds[minimum:], minimum):
            if size > left:
                break
            yield from visit(left - size, i, chosen + [(size, cyclic)])

    return visit(n, 0, [])


def encode(a_count, shape=None):
    cnf, pool = CNF(), IDPool()
    vertices = tuple(range(13))
    a_vertices = tuple(range(a_count))

    def ident(*label):
        return pool.id(label)

    def edge(name, i, j):
        return ident(name, min(i, j), max(i, j))

    def typ(v, pair):
        return ident('type', v, *pair)

    def impure(v):
        return ident('impure', v)

    def count(how, lits, bound, *unless):
        lits = list(lits)
        if bound < 0 or (bound > len(lits) and how == 'equals'):
            cnf.append(list(unless))
            return
        encoded = getattr(CardEnc, how)(lits, bound=bound, vpool=pool)
        cnf.extend([list(unless) + clause for clause in encoded.clauses])

    def conj(label, *lits):
        p = ident(*label)
        cnf.extend([[-p, lit] for lit in lits])
        cnf.append([p, *[-lit for lit in lits]])
        return p

    for v in vertices:
        count('equals', (typ(v, pair) for pair in TYPES), 1)
        cnf.append([(1 if v < a_count else -1) * typ(v, A)])
        for b, c in TYPES:
            count('equals', (edge('bare', v, w) for w in vertices if w != v), b - c, -typ(v, (b, c)))
        for pair in (A, Y):
            cnf.append([-typ(v, pair), -impure(v)])
    if shape:
        n, edges = shape_edges(shape)
        if n != a_count:
            raise ValueError('Shape order does not equal A count')
        for u, v in combinations(a_vertices, 2):
            cnf.append([(1 if (u, v) in edges else -1) * edge('bare', u, v)])
    for u, v, w in combinations(vertices, 3):
        cnf.append([-edge('bare', u, v), -edge('bare', u, w), -edge('bare', v, w)])
    # As the non-A labels are interchangeable, order their contact masks.
    for v in range(a_count, 12):
        previous = None
        for w in a_vertices:
            left, right = edge('bare', v, w), edge('bare', v + 1, w)
            cnf.append(([-previous] if previous is not None else []) + [-left, right])
            equal_prefix = ident('prefix', v, w)
            cnf.extend(([-equal_prefix, -left, right], [-equal_prefix, left, -right]))
            if previous is not None:
                cnf.append([-equal_prefix, previous])
            cnf.extend(([equal_prefix, left, right] + ([-previous] if previous is not None else []),
                        [equal_prefix, -left, -right] + ([-previous] if previous is not None else [])))
            previous = equal_prefix

    is_nine = {v: ident('nine', v) for v in vertices}
    for v in vertices:
        nine_types = [typ(v, (9, c)) for c in range(7)]
        cnf.append([-is_nine[v], *nine_types])
        cnf.extend([[-lit, is_nine[v]] for lit in nine_types])
    deficits = {}
    for v in vertices:
        for loss in (1, 2, 3):
            bit = ident('deficit-at-least', v, loss)
            matching = [typ(v, pair) for pair in ANCHOR_TYPES if pair[1] <= 6 - loss]
            cnf.append([-bit, *matching])
            cnf.extend([[-lit, bit] for lit in matching])
            deficits[v, loss] = bit

    for u in a_vertices:
        eligible = tuple(v for v in vertices if v != u)
        count('atmost', (edge('bare', u, v) for v in a_vertices if v != u), 2)
        old_impure = [conj(('old-impure', u, v), edge('bare', u, v), impure(v)) for v in eligible]
        cnf.append(old_impure)
        old_bad = [conj(('old-bad', u, v), edge('bare', u, v), impure(v), is_nine[v])
                   for v in eligible]
        count('atmost', old_bad, 1)
        chosen = {v: ident('take', u, v) for v in eligible}
        count('equals', chosen.values(), 5)
        count('atleast', (chosen[v] for v in a_vertices if v != u), 2)
        taken_eights = [conj(('take-eight', u, v), chosen[v], -is_nine[v]) for v in eligible]
        count('atmost', taken_eights, 1)
        for v in eligible:
            cnf.append([-edge('bare', u, v), chosen[v]])
            cnf.append([-edge('bare', u, v), is_nine[v], impure(v)])
            cnf.append([-chosen[v], *[typ(v, pair) for pair in ANCHOR_TYPES]])
            # Without a bad old spoke, an eight-degree old spoke is a giant,
            # so cannot be a (8,6) of ordinary degree at most ten.
            cnf.append([-edge('bare', u, v), -typ(v, (8, 6)), *old_bad])
            old_z_giant = conj(('old-z-giant', u, v), edge('bare', u, v), typ(v, Z), *[-p for p in old_bad])
            # A (8,5) giant must have all three old high neighbors pure of
            # degree nine, and at least two of them are (9,6).
            for w in vertices:
                if w != v:
                    cnf.extend(([-old_z_giant, -edge('bare', v, w), is_nine[w]],
                                [-old_z_giant, -edge('bare', v, w), -impure(w)]))
            count('atleast', (edge('bare', v, w) for w in a_vertices if w != v), 2, -old_z_giant)
        for v, w in combinations(eligible, 2):
            cnf.append([-chosen[v], -chosen[w], -edge('bare', v, w)])

        old_cross_over = []
        weak, zero, excess = [], [], []
        for v in eligible:
            # When old spokes all have degree nine, the private-fiber count
            # allows at most one high outsider with three ordinary contacts.
            old_contact = [conj(('old-contact', u, w, v), edge('bare', u, w), edge('bare', w, v))
                           for w in eligible if w != v]
            triple_old = ident('triple-old', u, v)
            count('atmost', old_contact, 2, triple_old)
            old_cross_over.append(triple_old)
            one_low, two_low, one_high = (ident(name, u, v) for name in ('weak', 'zero', 'excess'))
            weak.append(one_low)
            zero.append(two_low)
            excess.append(one_high)
            cnf.extend(([-two_low, one_low], [-one_low, -one_high],
                        [-one_low, -chosen[v]], [-one_high, -chosen[v]]))
            incidence = [conj(('incidence', u, w, v), chosen[w], edge('bare', w, v))
                         for w in eligible if w != v]
            count('equals', incidence, 2, chosen[v], one_low, one_high)
            count('equals', incidence, 1, -one_low, two_low)
            count('equals', incidence, 0, -two_low)
            count('equals', incidence, 3, -one_high)
        any_old_eight = [conj(('old-eight', u, v), edge('bare', u, v), -is_nine[v]) for v in eligible]
        count('atmost', old_cross_over, 1, *any_old_eight)
        count('atmost', old_cross_over, 2, *old_bad)
        taken_deficits = [conj(('take-deficit', u, v, loss), chosen[v], deficits[v, loss])
                          for v in eligible for loss in (1, 2, 3)]
        count('atmost', [*taken_deficits, *weak, *zero], 3)
        count('atmost', excess, 1)
        for extra in excess:
            cnf.extend([[-extra, -eight] for eight in taken_eights])
    return cnf, pool



SHAPE_COUNTS = {4: 6, 5: 9, 6: 15, 7: 22, 8: 35, 9: 51, 10: 77}


def main():
    parser = ArgumentParser()
    parser.add_argument("a_count", type=int, choices=SHAPE_COUNTS, nargs="?")
    parser.add_argument("--solver", default="cadical195")
    arguments = parser.parse_args()
    counts = SHAPE_COUNTS if arguments.a_count is None else (arguments.a_count,)
    total = 0
    for count in counts:
        shapes = tuple(all_shapes(count))
        if len(shapes) != SHAPE_COUNTS[count]:
            raise RuntimeError(f"Unexpected component shape count for {count}")
        for shape in shapes:
            formula, _ = encode(count, shape)
            with Solver(name=arguments.solver, bootstrap_with=formula.clauses) as solver:
                if solver.solve() is not False:
                    raise RuntimeError(f"High graph was not excluded: {count}, {shape}")
            total += 1
        print(f"{count} six-spoke degree-nine highs: all {len(shapes)} shapes UNSAT.", flush=True)
    print(f"All {total} high-graph tests were UNSAT.")


if __name__ == "__main__":
    main()
