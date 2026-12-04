"""Exact OPB export of the unrestricted fourteen-eight-spoke native formula.

No auxiliary variables, support cap, additional assumptions, or symmetry
constraints are introduced. Repeated native literals retain their weights.
This is an export/identity check, not a proof of the graph-to-formula reduction.
"""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys


EXPECTED_VARIABLES = 61630
EXPECTED_CLAUSES = 450376
EXPECTED_CARDS = 15686
EXPECTED_CLAUSE_HASH = '8df4acc3ae40bffb14287f96d666b4221a11f2619611c62af70b30a0ef693df1'
EXPECTED_NATIVE_HASH = '4776bbe018a954bc088523d72abb3bfa653817b94c8023b5117904236c94a5d8'


def file_hash(path):
    digest = sha256()
    with Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            digest.update(block)
    return digest.hexdigest()


def opb_line(weights, bound):
    terms = []
    for literal, weight in sorted(weights.items(), key=lambda row: (abs(row[0]), row[0] < 0)):
        if not isinstance(literal, int) or literal == 0 or not isinstance(weight, int) or weight <= 0:
            raise ValueError('OPB requires positive integer weights on nonzero signed literals')
        terms.append(f'+{weight} {"~" if literal < 0 else ""}x{abs(literal)}')
    return ' '.join(terms) + f' >= {bound};\n'


def parse_line(line):
    left, right = line.strip().rstrip(';').split('>=')
    terms = left.split()
    if len(terms) % 2:
        raise ValueError('Malformed OPB term list')
    weights = Counter()
    for offset in range(0, len(terms), 2):
        weight, variable = int(terms[offset]), terms[offset + 1]
        sign = -1 if variable.startswith('~') else 1
        variable = variable.removeprefix('~')
        if not variable.startswith('x') or int(variable[1:]) <= 0 or weight <= 0:
            raise ValueError('Malformed positive OPB coefficient/literal')
        weights[sign * int(variable[1:])] += weight
    return weights, int(right.strip())


def clause_line(literals):
    return opb_line(Counter(literals), 1)


def atmost_line(literals, bound):
    # sum l <= b iff sum (1-l) >= len(l)-b, with multiplicities intact.
    return opb_line(Counter(-literal for literal in literals), len(literals) - bound)


def truth(literal, assignment):
    return assignment[abs(literal)] if literal > 0 else 1 - assignment[-literal]


def self_test():
    tested = 0
    for literals in [(), (1,), (-1,), (1, 1, -2), (1, -1, 2), (-1, -1, 2, 2)]:
        for bound in range(-1, len(literals) + 2):
            for guard in [None, 3, -3]:
                if guard is None:
                    native, native_bound = literals, bound
                elif bound < 0:
                    # The original recorder emits the clause [-guard].
                    native, native_bound = (guard,), 0
                elif bound >= len(literals):
                    native, native_bound = (), 0
                else:
                    native = literals + (guard,) * (len(literals) - bound)
                    native_bound = len(literals)
                weights, rhs = parse_line(atmost_line(native, native_bound))
                for values in product((0, 1), repeat=3):
                    assignment = dict(enumerate(values, 1))
                    expected = (guard is not None and not truth(guard, assignment)) or sum(truth(lit, assignment) for lit in literals) <= bound
                    actual = sum(weight * truth(lit, assignment) for lit, weight in weights.items()) >= rhs
                    if expected != actual:
                        raise AssertionError((literals, bound, guard, values))
                    tested += 1
        weights, rhs = parse_line(clause_line(literals))
        for values in product((0, 1), repeat=3):
            assignment = dict(enumerate(values, 1))
            assert any(truth(lit, assignment) for lit in literals) == (sum(weight * truth(lit, assignment) for lit, weight in weights.items()) >= rhs)
            tested += 1
    return tested


def export(output, recorder_root):
    sys.path.insert(0, str(recorder_root.resolve()))
    from Order67AllLeafCNF import record_formula
    model, fingerprint = record_formula()
    expected = {'variables': EXPECTED_VARIABLES, 'ordinary_clauses': EXPECTED_CLAUSES,
                'native_cardinalities': EXPECTED_CARDS, 'ordinary_clauses_sha256': EXPECTED_CLAUSE_HASH,
                'native_cardinalities_sha256': EXPECTED_NATIVE_HASH}
    for key, value in expected.items():
        if fingerprint[key] != value:
            raise ValueError(f'Unrestricted formula fingerprint changed: {key}')
    output.parent.mkdir(parents=True, exist_ok=True)
    header = f'* #variable= {EXPECTED_VARIABLES} #constraint= {EXPECTED_CLAUSES + EXPECTED_CARDS} #equal= 0 intsize= 64\n'
    with output.open('w', encoding='ascii', newline='\n') as stream:
        stream.write(header)
        for clause in model.cnf:
            stream.write(clause_line(clause))
        for literals, bound in model.native_constraints():
            stream.write(atmost_line(literals, bound))
    # Independently parse the written file and recover every source multiset
    # and bound. Equality of these identities proves the line transformation
    # for all Boolean assignments, without sampling graph instances.
    with output.open(encoding='ascii') as stream:
        if next(stream) != header:
            raise ValueError('OPB header changed')
        for clause in model.cnf:
            weights, bound = parse_line(next(stream))
            if weights != Counter(clause) or bound != 1:
                raise ValueError('Ordinary clause did not survive the OPB round trip')
        for literals, bound in model.native_constraints():
            weights, rhs = parse_line(next(stream))
            restored = Counter({-literal: weight for literal, weight in weights.items()})
            if restored != Counter(literals) or sum(weights.values()) - rhs != bound:
                raise ValueError('Weighted native constraint did not survive the OPB round trip')
        if stream.read():
            raise ValueError('Unexpected trailing OPB constraints')
    record = {
        'scope': 'Exact unrestricted fourteen-eight-spoke native formula; no support cap or new assumptions',
        'research_commit': 'e571622c506979b9f7a4736a5a1ded5c94a5e06a',
        'native_fingerprint': fingerprint,
        'opb': {'path': output.name, 'sha256': file_hash(output), 'bytes': output.stat().st_size,
                'variables': EXPECTED_VARIABLES, 'constraints': EXPECTED_CLAUSES + EXPECTED_CARDS,
                'additional_variables': 0, 'exact_round_trip_checked': True},
        'exporter_sha256': file_hash(__file__),
        'recorder_sha256': file_hash(recorder_root / 'Order67AllLeafCNF.py'),
        'algebra_controls': self_test(),
        'proof_status': 'not-yet-proved',
        'graph_to_formula_status': 'written reduction, not formalized by this export',
    }
    output.with_suffix('.export.json').write_text(json.dumps(record, sort_keys=True, indent=2) + '\n')
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--recorder-root', type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument('--self-test', action='store_true')
    args = parser.parse_args()
    if args.self_test:
        print(f'{self_test()} guarded/weighted Boolean controls passed')
    if args.output is not None:
        print(json.dumps(export(args.output.resolve(), args.recorder_root.resolve()), indent=2))
    elif not args.self_test:
        parser.error('Expected --output or --self-test')


if __name__ == '__main__':
    main()
