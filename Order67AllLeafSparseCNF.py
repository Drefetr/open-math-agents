"""Add entailed sparse residual bounds to the exact unrestricted CNF.

For each physical-copy partition X + Z = T <= 53, the original lower bound
X >= 53 - m implies Z <= m. The original guarded X >= 54 - r implies the
guarded Z <= r - 1. The original CNF is retained in full.
"""

import argparse
from itertools import product
import json
from pathlib import Path
import shutil
from time import monotonic

from pysat.card import ITotalizer
from pysat.solvers import Solver

from Order67AllLeafCNF import EXPECTED_CNF as BASE_CNF, file_hash, record_formula, sequence_hash
from Order67FourteenHighTwelveFourSupports import residual_limits


EXPECTED_CNF = {
    'variables': 2679958,
    'clauses': 13074995,
    'bytes': 320719437,
    'sha256': 'b12cf5a417ed1f63a110cbd598cb40d29d63f70c1f2ef883bfed2d5a1e237a64',
}


def residual_caps(model):
    """Check the exact original premises and return their entailed sparse caps."""
    native = set(model.cardinalities)
    incidence = model.physical_low_copies()
    physical = tuple(v for mask, copies in incidence for v in copies)
    if any(not mask for mask, _ in incidence) or len(physical) != len(set(physical)):
        raise ValueError('Physical nonempty copies are not distinct')
    if (physical, 53, None) not in native:
        raise ValueError('The original total-nonempty upper bound is missing')
    groups = {}
    partitions = []
    for support, (maximum, limits) in residual_limits().items():
        contacted = tuple(v for mask, copies in incidence if mask & support for v in copies)
        missed = tuple(v for mask, copies in incidence if not mask & support for v in copies)
        if set(contacted) & set(missed) or set(contacted) | set(missed) != set(physical):
            raise ValueError('Contacted and missed copies do not partition the physical copies')
        negative = tuple(-v for v in contacted)
        if (negative, len(contacted) - (53 - maximum), None) not in native:
            raise ValueError(f'The original unguarded contact bound is missing at support {support}')
        bounds = groups.setdefault(missed, [])
        bounds.append((maximum, None))
        guards = []
        for residual in limits:
            name = ('smaller residual', support, residual)
            if name not in model.variables.obj2id:
                raise ValueError(f'Missing original residual guard {name}')
            guard = model.variables.obj2id[name]
            if (negative, len(contacted) - (54 - residual), guard) not in native:
                raise ValueError(f'The original guarded contact bound is missing at {name}')
            bounds.append((residual - 1, guard))
            guards.append((residual, guard))
        partitions.append((support, contacted, missed, maximum, guards))
    if model.variables.top != 61630 or len(groups) != 576:
        raise ValueError('The original variable pool or residual support count has changed')
    evidence = {
        'physical_nonempty_copies': len(physical),
        'total_nonempty_bound': 53,
        'partitions': len(partitions),
        'added_bounds': sum(len(bounds) for bounds in groups.values()),
        'physical_copy_list_sha256': sequence_hash(physical),
        'partition_and_guard_map_sha256': sequence_hash(partitions),
        'premise': 'contacted + missed = total_nonempty <= 53',
        'unguarded_implication': 'contacted >= 53 - maximum implies missed <= maximum',
        'guarded_implication': 'guard implies contacted >= 54 - r, hence guard implies missed <= r - 1',
    }
    return groups, evidence


def append_caps(groups, top, emit):
    for literals, bounds in groups.items():
        active = [(bound, guard) for bound, guard in bounds if bound < len(literals)]
        if not active:
            continue
        if min(bound for bound, _ in active) < 0:
            raise ValueError('Sparse residual bounds must be nonnegative')
        with ITotalizer(lits=literals, ubound=max(bound for bound, _ in active), top_id=top) as counter:
            for clause in counter.cnf.clauses:
                emit(clause)
            for bound, guard in active:
                clause = [-counter.rhs[bound]]
                if guard is not None:
                    clause.insert(0, -guard)
                emit(clause)
            top = counter.top_id
    return top


def export_cnf(base_path, path):
    start = monotonic()
    base_path, path = Path(base_path), Path(path)
    if base_path.resolve() == path.resolve():
        raise ValueError('The augmented CNF must have a separate output path')
    if file_hash(base_path) != BASE_CNF['sha256']:
        raise ValueError('Base CNF is not the pinned exact unrestricted instance')
    model, fingerprint = record_formula()
    groups, evidence = residual_caps(model)
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(path.suffix + '.partial')
    count = BASE_CNF['clauses']
    with temporary.open('w+', encoding='ascii', newline='\n') as output:
        output.write(' ' * 79 + '\n')
        with base_path.open(encoding='ascii') as source:
            source.readline()
            shutil.copyfileobj(source, output)

        def emit(clause):
            nonlocal count
            output.write(' '.join(map(str, clause)) + ' 0\n')
            count += 1

        top = append_caps(groups, BASE_CNF['variables'], emit)
        header = f'p cnf {top} {count}'
        if len(header) > 79:
            raise ValueError('DIMACS header exceeds its reserved space')
        output.seek(0)
        output.write(header.ljust(79) + '\n')
    temporary.replace(path)
    result = {
        'profile': 'unrestricted-fourteen-eight-spoke-highs',
        'support_count_bound': None,
        'normalized_first_support': 5462,
        'native_formula': fingerprint,
        'encoding': 'shared-binary-plus-sparse-residual-totalizers-v1',
        'base_cnf_sha256': BASE_CNF['sha256'],
        'augmentation': evidence,
        'cnf': {'path': path.name, 'variables': top, 'clauses': count,
                'bytes': path.stat().st_size, 'sha256': file_hash(path)},
        'export_seconds': monotonic() - start,
    }
    if any(result['cnf'][key] != value for key, value in EXPECTED_CNF.items()):
        raise ValueError('Unexpected augmented CNF identity')
    return result


def self_test():
    checked = 0
    for size in range(1, 9):
        literals = tuple(range(1, size + 1))
        for bound in range(size + 1):
            for guard in (None, size + 1, -(size + 1)):
                clauses = []
                append_caps({literals: [(bound, guard)]}, size + 1, clauses.append)
                with Solver(name='cadical195', bootstrap_with=clauses) as solver:
                    for values in product((False, True), repeat=size + 1):
                        expected = guard is not None and values[-1] != (guard > 0) or sum(values[:size]) <= bound
                        assumptions = [i + 1 if value else -(i + 1) for i, value in enumerate(values)]
                        if solver.solve(assumptions=assumptions) != expected:
                            raise AssertionError((size, bound, guard, values))
                        checked += 1
    clauses = []
    append_caps({(1, 2, 3, 4, 5): [(1, 6), (3, -7)]}, 7, clauses.append)
    with Solver(name='cadical195', bootstrap_with=clauses) as solver:
        for values in product((False, True), repeat=7):
            count = sum(values[:5])
            expected = (not values[5] or count <= 1) and (values[6] or count <= 3)
            assumptions = [i + 1 if value else -(i + 1) for i, value in enumerate(values)]
            if solver.solve(assumptions=assumptions) != expected:
                raise AssertionError(('shared totalizer', values))
            checked += 1
    return checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--base-cnf', type=Path)
    parser.add_argument('--cnf', type=Path)
    parser.add_argument('--self-test', action='store_true')
    args = parser.parse_args()
    if args.self_test:
        print(f'Sparse totalizer encoding passed {self_test()} arithmetic assignments', flush=True)
    if args.cnf is not None:
        if args.base_cnf is None:
            parser.error('--cnf requires --base-cnf')
        report = export_cnf(args.base_cnf, args.cnf)
        args.cnf.with_suffix('.export.json').write_text(json.dumps(report, indent=2) + '\n')
        print(json.dumps(report, indent=2), flush=True)
    if not args.self_test and args.cnf is None:
        parser.error('Choose --self-test, --cnf, or both')


if __name__ == '__main__':
    main()
