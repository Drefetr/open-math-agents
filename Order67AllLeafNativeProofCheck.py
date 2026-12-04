"""Small feasibility checks for native GlueCard4 DRUP -> checked LRAT.

These are controls, not an unrestricted fourteen-mark certificate. The full
native replay is deliberately not launched by this script.
"""

import argparse
from importlib.metadata import version
import json
from pathlib import Path
import shutil
import subprocess
from time import monotonic

from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Solver

from Order67AllLeafCNF import BinarySums, file_hash


def guarded(literals, bound, guard):
    return tuple(literals) + (guard,) * (len(literals) - bound), len(literals)


def controls():
    seven = tuple(range(1, 8))
    yield 'opposed-thresholds', [], [(seven, 3), (tuple(-v for v in seven), 3)], False
    pigeons = [[4 * p + h + 1 for h in range(4)] for p in range(5)]
    holes = [(tuple(4 * p + h + 1 for p in range(5)), 1) for h in range(4)]
    yield 'pigeonhole-five-four', pigeons, holes, False
    weighted = (1, 1, -2, 3, 3)
    other = (1, -2, 3, 4)
    cards = [guarded(weighted, 2, 5), guarded(tuple(-v for v in weighted), 2, 5),
             guarded(other, 1, -6), guarded(tuple(-v for v in other), 2, -6)]
    yield 'guarded-weighted', [[5, -6]], cards, False
    yield 'inactive-guards-satisfiable', [], cards, True


def run(command, log):
    start = monotonic()
    with log.open('w') as stream:
        result = subprocess.run([str(part) for part in command], stdout=stream,
                                stderr=subprocess.STDOUT, check=False)
    return {'command': [str(part) for part in command], 'returncode': result.returncode,
            'wall_seconds': monotonic() - start, 'log': log.name, 'log_sha256': file_hash(log)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--drat-trim', required=True, type=Path)
    parser.add_argument('--lrat-trim', required=True, type=Path)
    parser.add_argument('--lean-checker', required=True, type=Path)
    parser.add_argument('--compare-binary', action='store_true',
                        help='Also try the same native traces against compact binary counters.')
    args = parser.parse_args()
    for name in ('drat_trim', 'lrat_trim', 'lean_checker'):
        path = getattr(args, name)
        found = path.resolve() if path.is_file() else shutil.which(str(path))
        if found is None:
            parser.error(f'Executable not found: {path}')
        setattr(args, name, Path(found))
    directory = args.directory.resolve()
    directory.mkdir(parents=True, exist_ok=True)
    records = []
    for name, ordinary, cards, expected_sat in controls():
        maximum = max(abs(v) for row in ordinary + [list(literals) for literals, _ in cards] for v in row)
        with Solver(name='gluecard4', with_proof=True, use_timer=True) as solver:
            for literals, bound in cards:
                solver.add_atmost(literals, bound)
            solver.append_formula(ordinary)
            satisfiable = solver.solve()
            trace = solver.get_proof()
            native_seconds = solver.time()
            native_stats = solver.accum_stats()
        if satisfiable != expected_sat:
            raise ValueError(f'Unexpected native result for {name}')
        record = {'name': name, 'native_satisfiable': satisfiable, 'native_seconds': native_seconds,
                  'native_stats': native_stats, 'native_variables': maximum,
                  'native_cardinalities': len(cards), 'ordinary_clauses': len(ordinary)}
        if satisfiable:
            records.append(record)
            continue
        pool = IDPool(start_from=maximum + 1)
        clauses = list(ordinary)
        for literals, bound in cards:
            clauses.extend(CardEnc.atmost(literals, bound, vpool=pool,
                                         encoding=EncType.seqcounter).clauses)
        formula = directory / f'{name}.cnf'
        drup = directory / f'{name}.drup'
        lrat = directory / f'{name}.lrat'
        normalized = directory / f'{name}.trimmed.lrat'
        cnf = CNF(from_clauses=clauses)
        cnf.to_file(formula)
        drup.write_text('\n'.join(trace) + '\n')
        record['encoding'] = {'name': 'pysat-seqcounter', 'variables': cnf.nv,
                              'clauses': len(clauses), 'cnf_sha256': file_hash(formula),
                              'cnf_bytes': formula.stat().st_size, 'drup_lines': len(trace),
                              'drup_sha256': file_hash(drup), 'drup_bytes': drup.stat().st_size}
        result = run([args.drat_trim, formula, drup, '-U', '-L', lrat],
                     directory / f'{name}.drat-trim.log')
        record['drat_trim'] = result
        if result['returncode'] != 0 or 's VERIFIED' not in (directory / result['log']).read_text():
            raise ValueError(f'Native DRUP is not verified against the clausal encoding: {name}')
        result = run([args.lrat_trim, formula, lrat, normalized],
                     directory / f'{name}.lrat-trim.log')
        record['lrat_trim'] = result
        if result['returncode'] != 20 or 's VERIFIED' not in (directory / result['log']).read_text():
            raise ValueError(f'Converted LRAT is not verified: {name}')
        result = run([args.lean_checker, '--pair', formula, normalized],
                     directory / f'{name}.lean.log')
        record['lean'] = result
        if result['returncode'] != 0 or 'accepted 1 certificate' not in (directory / result['log']).read_text():
            raise ValueError(f'Lean rejected converted LRAT: {name}')
        record['checked_control_refutation'] = True
        record['normalized_lrat_sha256'] = file_hash(normalized)
        record['normalized_lrat_bytes'] = normalized.stat().st_size
        if args.compare_binary:
            binary_clauses = list(ordinary)
            binary = BinarySums(maximum, binary_clauses.append)
            for literals, bound in cards:
                binary.at_most(literals, bound)
            binary_formula = directory / f'{name}.binary.cnf'
            CNF(from_clauses=binary_clauses).to_file(binary_formula)
            comparison = run([args.drat_trim, binary_formula, drup, '-U'],
                             directory / f'{name}.binary-drat.log')
            comparison.update(variables=binary.top, clauses=len(binary_clauses),
                              cnf_sha256=file_hash(binary_formula),
                              verified='s VERIFIED' in (directory / comparison['log']).read_text())
            record['binary_comparison'] = comparison
        records.append(record)
        print(f'{name}: native UNSAT -> DRUP verified -> LRAT verified by C and Lean', flush=True)
    report = {'scope': 'small controls only; no full unrestricted native proof run',
              'python_sat': version('python-sat'), 'source_sha256': file_hash(__file__),
              'tools': {name: {'path': str(path.resolve()), 'sha256': file_hash(path)}
                        for name, path in [('drat_trim', args.drat_trim), ('lrat_trim', args.lrat_trim),
                                           ('lean_checker', args.lean_checker)]},
              'controls': records}
    (directory / 'controls.json').write_text(json.dumps(report, indent=2) + '\n')
    print('All small controls passed; the unrestricted certificate remains separate.', flush=True)


if __name__ == '__main__':
    main()
