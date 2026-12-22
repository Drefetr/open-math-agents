"""Necessary bare-high constraints for the last two uniform Y-terminal types."""

from argparse import ArgumentParser
from itertools import combinations

from pysat.card import CardEnc
from pysat.formula import CNF, IDPool
from pysat.solvers import Solver


def build(m, k, n, f):
    pool = IDPool()
    cnf = CNF()
    vertices = range(13)
    ys = tuple(range(m))
    xs = tuple(range(m, m + k))
    zs = tuple(range(m + k, m + k + n))
    fs = tuple(range(m + k + n, m + k + n + f))
    other = tuple(range(m + k + n + f, 13))

    def edge(a, b):
        return pool.id(('edge', min(a, b), max(a, b)))

    def sel(u, a):
        return pool.id(('select', u, a))

    def contact(u, a, b):
        value = pool.id(('contact', u, a, b))
        e = edge(a, b)
        choose = sel(u, a)
        cnf.extend([[-value, e], [-value, choose], [value, -e, -choose]])
        return value

    def equal(lits, bound, *unless):
        if bound < 0 or bound > len(lits):
            cnf.append(list(unless))
            return
        encoded = CardEnc.equals(list(lits), bound=bound, vpool=pool)
        cnf.extend([list(unless) + clause for clause in encoded.clauses])

    for triple in combinations(vertices, 3):
        cnf.append([-edge(a, b) for a, b in combinations(triple, 2)])

    for vertex_set, degree in ((ys, 4), (xs, 2), (zs, 3), (fs, 1)):
        for a in vertex_set:
            equal([edge(a, b) for b in vertices if a != b], degree)

    terminal_y, terminal_x, terminal_z = (1, 3, 2) if not f else (2, 2, 1)
    for y in ys:
        cnf.append([-sel(y, y)])
        for group, count in ((ys, terminal_y), (xs, terminal_x), (zs, terminal_z), (fs, f)):
            equal([sel(y, a) for a in group], count)
        for a in other:
            cnf.append([-sel(y, a)])
        for a, b in combinations(vertices, 2):
            cnf.append([-sel(y, a), -sel(y, b), -edge(a, b)])
        for b in vertices:
            row = [contact(y, a, b) for a in vertices if a != b]
            if b == y:
                equal(row, 4)
            else:
                equal(row, 2, sel(y, b))

    for z in zs:
        active = pool.id(('active', z))
        for y in ys:
            cnf.append([-sel(y, z), active])
            cnf.append([-sel(y, z), sel(z, y)])
        cnf.append([-active, *[sel(y, z) for y in ys]])
        for a in vertices:
            cnf.append([-sel(z, a), active])
        equal([sel(z, a) for a in ys], 3, -active)
        equal([sel(z, a) for a in xs], 2, -active)
        for a in (*zs, *fs, *other):
            cnf.append([-sel(z, a)])
        for a, b in combinations(vertices, 2):
            cnf.append([-sel(z, a), -sel(z, b), -edge(a, b)])
        weak = {b: pool.id(('weak', z, b)) for b in vertices if b != z}
        equal(list(weak.values()), 1, -active)
        for b in vertices:
            row = [contact(z, a, b) for a in vertices if a != b]
            if b == z:
                equal(row, 3, -active)
            else:
                cnf.append([-weak[b], -sel(z, b)])
                equal(row, 1, -active, -weak[b])
                equal(row, 2, -active, sel(z, b), weak[b])

    return cnf


def run_profile(profile, solver_name):
    checked = 0
    nine_counts = (4,) if profile == 0 else (4, 5, 6)
    min_eight_six = 3 if profile == 0 else 2
    min_eight_five = 2 if profile == 0 else 1
    for nine_count in nine_counts:
        for eight_six in range(min_eight_six, 13 - nine_count - profile):
            for eight_five in range(min_eight_five, 14 - nine_count - profile - eight_six):
                case = nine_count, eight_six, eight_five, profile
                formula = build(*case)
                with Solver(name=solver_name, bootstrap_with=formula.clauses) as solver:
                    if solver.solve() is not False:
                        raise RuntimeError(f"High graph profile was not excluded: {case}")
                checked += 1
    expected = 15 if profile == 0 else 46
    if checked != expected:
        raise RuntimeError(f"Expected {expected} type counts, checked {checked}")
    print(f"Profile {profile}: all {checked} type counts UNSAT.", flush=True)


def main():
    parser = ArgumentParser()
    parser.add_argument("--solver", default="cadical195")
    parser.add_argument("--profile", type=int, choices=(0, 1))
    arguments = parser.parse_args()
    profiles = (0, 1) if arguments.profile is None else (arguments.profile,)
    for profile in profiles:
        run_profile(profile, arguments.solver)


if __name__ == "__main__":
    main()
